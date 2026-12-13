// ======================================================
// CSV.DFY - Partea A: citire si scriere CSV
// Dafny 3.5.4
// Include si tipurile comune Rand, Tabel si Rezultat.
// ======================================================

// ======================================================
// TIPURI COMUNE
// ======================================================

type Rand = seq<string>
type Tabel = seq<Rand>

datatype Rezultat<T> =
    Ok(valoare: T)
  | Eroare(mesaj: string)


// ------------------------------------------------------
// 1. STAREA PARSERULUI
// ------------------------------------------------------

datatype StareCsv = St(
    inQuotes: bool,
    camp: string,
    rand: Rand,
    tabel: Tabel,
    skipSpaces: bool,
    existaDate: bool
)

// ------------------------------------------------------
// 2. PARSER CSV RECURSIV
// ------------------------------------------------------

function ParseCsvAux(
    text: string,
    delim: char,
    quote: char,
    skipSpatii: bool,
    stare: StareCsv
): Rezultat<Tabel>
    decreases |text|
{
    if |text| == 0 then
        if stare.inQuotes then
            Eroare("Camp CSV cu ghilimele neinchise")
        else if stare.existaDate || |stare.camp| > 0 || |stare.rand| > 0 then
            Ok(stare.tabel + [stare.rand + [stare.camp]])
        else
            Ok(stare.tabel)
    else if stare.inQuotes then
        if text[0] == quote then
            if |text| > 1 && text[1] == quote then
                ParseCsvAux(
                    text[2..], delim, quote, skipSpatii,
                    St(true, stare.camp + [quote], stare.rand,
                       stare.tabel, false, true)
                )
            else
                ParseCsvAux(
                    text[1..], delim, quote, skipSpatii,
                    St(false, stare.camp, stare.rand,
                       stare.tabel, false, true)
                )
        else
            ParseCsvAux(
                text[1..], delim, quote, skipSpatii,
                St(true, stare.camp + [text[0]], stare.rand,
                   stare.tabel, false, true)
            )
    else if stare.skipSpaces && skipSpatii && text[0] == ' ' then
        ParseCsvAux(
            text[1..], delim, quote, skipSpatii,
            St(false, stare.camp, stare.rand, stare.tabel, true, true)
        )
    else if text[0] == quote && |stare.camp| == 0 then
        ParseCsvAux(
            text[1..], delim, quote, skipSpatii,
            St(true, stare.camp, stare.rand, stare.tabel, false, true)
        )
    else if text[0] == delim then
        ParseCsvAux(
            text[1..], delim, quote, skipSpatii,
            St(false, "", stare.rand + [stare.camp],
               stare.tabel, skipSpatii, true)
        )
    else if text[0] == '\n' then
        ParseCsvAux(
            text[1..], delim, quote, skipSpatii,
            St(false, "", [], stare.tabel + [stare.rand + [stare.camp]],
               false, false)
        )
    else if text[0] == '\r' then
        if |text| > 1 && text[1] == '\n' then
            ParseCsvAux(
                text[2..], delim, quote, skipSpatii,
                St(false, "", [], stare.tabel + [stare.rand + [stare.camp]],
                   false, false)
            )
        else
            ParseCsvAux(
                text[1..], delim, quote, skipSpatii,
                St(false, "", [], stare.tabel + [stare.rand + [stare.camp]],
                   false, false)
            )
    else
        ParseCsvAux(
            text[1..], delim, quote, skipSpatii,
            St(false, stare.camp + [text[0]], stare.rand,
               stare.tabel, false, true)
        )
}

function ParseCsv(
    text: string,
    delim: char,
    quote: char,
    skipSpatii: bool
): Rezultat<Tabel>
{
    ParseCsvAux(
        text, delim, quote, skipSpatii,
        St(false, "", [], [], false, false)
    )
}

// Variante uzuale: virgula si ghilimele duble.
function ParseCsvStandard(text: string): Rezultat<Tabel>
{
    ParseCsv(text, ',', '"', false)
}

// ------------------------------------------------------
// 3. VERIFICAREA LIMITEI -z N
// ------------------------------------------------------

predicate CampValid(camp: string, limita: nat)
{
    |camp| <= limita
}

predicate RandValid(rand: Rand, limita: nat)
    decreases |rand|
{
    if |rand| == 0 then true
    else CampValid(rand[0], limita) && RandValid(rand[1..], limita)
}

predicate TabelValid(tabel: Tabel, limita: nat)
    decreases |tabel|
{
    if |tabel| == 0 then true
    else RandValid(tabel[0], limita) && TabelValid(tabel[1..], limita)
}

function VerificaLimita(tabel: Tabel, limita: nat): Rezultat<Tabel>
    ensures TabelValid(tabel, limita) ==>
        VerificaLimita(tabel, limita) == Ok(tabel)
    ensures !TabelValid(tabel, limita) ==>
        VerificaLimita(tabel, limita) == Eroare("Un camp depaseste limita")
{
    if TabelValid(tabel, limita) then
        Ok(tabel)
    else
        Eroare("Un camp depaseste limita")
}

function ParseCsvCuLimita(
    text: string,
    delim: char,
    quote: char,
    skipSpatii: bool,
    limita: nat
): Rezultat<Tabel>
{
    match ParseCsv(text, delim, quote, skipSpatii)
    case Eroare(mesaj) => Eroare(mesaj)
    case Ok(tabel) => VerificaLimita(tabel, limita)
}

// ------------------------------------------------------
// 4. FUNCTII AUXILIARE PENTRU SCRIERE
// ------------------------------------------------------

function ContineCaracter(text: string, c: char): bool
    decreases |text|
{
    if |text| == 0 then false
    else text[0] == c || ContineCaracter(text[1..], c)
}

function EscapaGhilimele(text: string, quote: char): string
    decreases |text|
{
    if |text| == 0 then ""
    else if text[0] == quote then
        [quote, quote] + EscapaGhilimele(text[1..], quote)
    else
        [text[0]] + EscapaGhilimele(text[1..], quote)
}

function NecesitaGhilimele(camp: string, delim: char, quote: char): bool
{
    ContineCaracter(camp, delim) ||
    ContineCaracter(camp, quote) ||
    ContineCaracter(camp, '\n') ||
    ContineCaracter(camp, '\r')
}

// ------------------------------------------------------
// 5. SCRIEREA UNUI CAMP, RAND SI TABEL
// ------------------------------------------------------

predicate CampSimplu(camp: string, delim: char, quote: char)
{
    !NecesitaGhilimele(camp, delim, quote)
}

function NumarAparitii(text: string, c: char): nat
    decreases |text|
{
    if |text| == 0 then 0
    else (if text[0] == c then 1 else 0) + NumarAparitii(text[1..], c)
}

function ScrieCamp(camp: string, delim: char, quote: char): string
    ensures CampSimplu(camp, delim, quote) ==> ScrieCamp(camp, delim, quote) == camp
{
    if NecesitaGhilimele(camp, delim, quote) then
        [quote] + EscapaGhilimele(camp, quote) + [quote]
    else
        camp
}

function ScrieRand(rand: Rand, delim: char, quote: char): string
    decreases |rand|
{
    if |rand| == 0 then ""
    else if |rand| == 1 then
        ScrieCamp(rand[0], delim, quote)
    else
        ScrieCamp(rand[0], delim, quote) + [delim] +
        ScrieRand(rand[1..], delim, quote)
}

function ScrieTabel(tabel: Tabel, delim: char, quote: char): string
    decreases |tabel|
{
    if |tabel| == 0 then ""
    else if |tabel| == 1 then
        ScrieRand(tabel[0], delim, quote)
    else
        ScrieRand(tabel[0], delim, quote) + "\n" +
        ScrieTabel(tabel[1..], delim, quote)
}

function ScrieTabelStandard(tabel: Tabel): string
{
    ScrieTabel(tabel, ',', '"')
}


// ------------------------------------------------------
// 6. LEMA: O LINIE SIMPLA CU d DELIMITATORI ARE d+1 CAMPURI
// ------------------------------------------------------

function NumarDelimitatori(text: string, delim: char): nat
    decreases |text|
{
    if |text| == 0 then 0
    else (if text[0] == delim then 1 else 0) +
         NumarDelimitatori(text[1..], delim)
}

function SplitLinieAux(
    text: string, delim: char, camp: string, campuri: seq<string>
): seq<string>
    decreases |text|
{
    if |text| == 0 then campuri + [camp]
    else if text[0] == delim then
        SplitLinieAux(text[1..], delim, "", campuri + [camp])
    else
        SplitLinieAux(text[1..], delim, camp + [text[0]], campuri)
}

function SplitLinieSimpla(text: string, delim: char): seq<string>
{
    SplitLinieAux(text, delim, "", [])
}

lemma SplitLinieAuxNumar(
    text: string, delim: char, camp: string, campuri: seq<string>
)
    decreases |text|
    ensures |SplitLinieAux(text, delim, camp, campuri)| ==
        |campuri| + NumarDelimitatori(text, delim) + 1
{
    if |text| == 0 {
        assert NumarDelimitatori(text, delim) == 0;
        assert SplitLinieAux(text, delim, camp, campuri) == campuri + [camp];
        assert |campuri + [camp]| == |campuri| + 1;
    } else if text[0] == delim {
        SplitLinieAuxNumar(text[1..], delim, "", campuri + [camp]);
        assert SplitLinieAux(text, delim, camp, campuri) ==
            SplitLinieAux(text[1..], delim, "", campuri + [camp]);
        assert |SplitLinieAux(text[1..], delim, "", campuri + [camp])| ==
            |campuri + [camp]| + NumarDelimitatori(text[1..], delim) + 1;
        assert |campuri + [camp]| == |campuri| + 1;
        assert NumarDelimitatori(text, delim) ==
            1 + NumarDelimitatori(text[1..], delim);
        calc {
            |SplitLinieAux(text, delim, camp, campuri)|;
            == |SplitLinieAux(text[1..], delim, "", campuri + [camp])|;
            == |campuri + [camp]| + NumarDelimitatori(text[1..], delim) + 1;
            == |campuri| + 1 + NumarDelimitatori(text[1..], delim) + 1;
            == |campuri| + NumarDelimitatori(text, delim) + 1;
        }
    } else {
        SplitLinieAuxNumar(text[1..], delim, camp + [text[0]], campuri);
        assert SplitLinieAux(text, delim, camp, campuri) ==
            SplitLinieAux(text[1..], delim, camp + [text[0]], campuri);
        assert |SplitLinieAux(text[1..], delim, camp + [text[0]], campuri)| ==
            |campuri| + NumarDelimitatori(text[1..], delim) + 1;
        assert NumarDelimitatori(text, delim) ==
            NumarDelimitatori(text[1..], delim);
        calc {
            |SplitLinieAux(text, delim, camp, campuri)|;
            == |SplitLinieAux(text[1..], delim, camp + [text[0]], campuri)|;
            == |campuri| + NumarDelimitatori(text[1..], delim) + 1;
            == |campuri| + NumarDelimitatori(text, delim) + 1;
        }
    }
}

lemma SplitLinieAreDelimitatoriPlusUnu(text: string, delim: char)
    ensures |SplitLinieSimpla(text, delim)| ==
        NumarDelimitatori(text, delim) + 1
{
    SplitLinieAuxNumar(text, delim, "", []);
}

// ------------------------------------------------------
// 7. SPECIFICATII SI LEME SIMPLE
// ------------------------------------------------------

lemma ScrieCampSimplu(camp: string, delim: char, quote: char)
    requires CampSimplu(camp, delim, quote)
    ensures ScrieCamp(camp, delim, quote) == camp
{
}

// ------------------------------------------------------
// 8. TESTE LEMA, ROUND-TRIP SI LIMITE
// ------------------------------------------------------

// Testele returneaza true daca toate cazurile din metoda sunt corecte.
// Ele pot fi apelate dintr-un Main sau separat in mediul de testare.

method testLemaDelimitatori() returns (ok: bool)
{
    SplitLinieAreDelimitatoriPlusUnu("Ana", ',');
    SplitLinieAreDelimitatoriPlusUnu("Ana,21", ',');
    SplitLinieAreDelimitatoriPlusUnu("Ana,,Iasi", ',');
    SplitLinieAreDelimitatoriPlusUnu(",,", ',');
    ok := SplitLinieAux("Ana", ',', "", []) == ["Ana"] &&
          SplitLinieAux("Ana,21", ',', "", []) == ["Ana", "21"] &&
          SplitLinieAux("Ana,,Iasi", ',', "", []) == ["Ana", "", "Iasi"] &&
          SplitLinieAux(",,", ',', "", []) == ["", "", ""];
}

method testRoundTrip() returns (ok: bool)
{
    var tabel := [["nume", "oras"], ["Ana", "Iasi"], ["Mihai", "Cluj"]];
    var text := ScrieTabel(tabel, ',', '"');
    var tabelCuVirgula := [["nume", "oras"], ["Popescu, Ion", "Iasi"]];
    var textCuVirgula := ScrieTabel(tabelCuVirgula, ',', '"');
    ok := text == "nume,oras\nAna,Iasi\nMihai,Cluj" &&
          ParseCsv(text, ',', '"', false) == Ok(tabel) &&
          ParseCsv(textCuVirgula, ',', '"', false) == Ok(tabelCuVirgula);
}

method testLimitaCampuri() returns (ok: bool)
{
    ok := VerificaLimita([], 0) == Ok([]) &&
          VerificaLimita([["", ""]], 0) == Ok([["", ""]]) &&
          VerificaLimita([["Ana"]], 3) == Ok([["Ana"]]) &&
          VerificaLimita([["Ana"]], 2) == Eroare("Un camp depaseste limita") &&
          ParseCsvCuLimita("Ana,21", ',', '"', false, 3) == Ok([["Ana", "21"]]) &&
          ParseCsvCuLimita("Ana,21", ',', '"', false, 1) == Eroare("Un camp depaseste limita");
}

method test1() returns (ok: bool)
{
    ok := ParseCsv("nume,varsta\nAna,21", ',', '"', false) ==
              Ok([["nume", "varsta"], ["Ana", "21"]]) &&
          ParseCsv("Ana;21", ';', '"', false) == Ok([["Ana", "21"]]) &&
          ParseCsv("Ana,,Iasi", ',', '"', false) == Ok([["Ana", "", "Iasi"]]) &&
          ParseCsv("\"Popescu, Ion\",21", ',', '"', false) ==
              Ok([["Popescu, Ion", "21"]]) &&
          ParseCsv("\"Ana \"\"Mara\"\"\",21", ',', '"', false) ==
              Ok([["Ana \"Mara\"", "21"]]) &&
          ParseCsv("Ana, 21", ',', '"', true) == Ok([["Ana", "21"]]) &&
          ParseCsv("\"Ana\nMaria\",21", ',', '"', false) ==
              Ok([["Ana\nMaria", "21"]]) &&
          ParseCsv("\"Ana,21", ',', '"', false) ==
              Eroare("Camp CSV cu ghilimele neinchise");
}

method test2() returns (ok: bool)
{
    ok := ScrieCamp("Ana", ',', '"') == "Ana" &&
          ScrieCamp("Popescu, Ion", ',', '"') == "\"Popescu, Ion\"" &&
          ScrieCamp("Ana \"Mara\"", ',', '"') == "\"Ana \"\"Mara\"\"\"" &&
          ScrieRand(["Ana", "21", "Iasi"], ',', '"') == "Ana,21,Iasi" &&
          ScrieTabel([["nume", "oras"], ["Ana", "Iasi"]], ',', '"') ==
              "nume,oras\nAna,Iasi" &&
          VerificaLimita([["Ana", "21"]], 3) == Ok([["Ana", "21"]]) &&
          VerificaLimita([["Ana", "21"]], 1) == Eroare("Un camp depaseste limita");
}

method testDelimitatori() returns (ok: bool)
{
    ok := ParseCsv("a\tb\n1\t2", '\t', '"', false) ==
              Ok([["a", "b"], ["1", "2"]]) &&
          ParseCsv("a;b", ';', '\'', false) == Ok([["a", "b"]]);
}
