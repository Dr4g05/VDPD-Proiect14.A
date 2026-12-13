
 // ======================================================
 // COLOANE.DFY
 // Partea B - Selectarea si excluderea coloanelor
 // Dafny 3.5.4
 // ======================================================

 type Rand = seq<string>
 type Tabel = seq<Rand>

 datatype Rezultat<T> =
     Ok(valoare: T)
   | Eroare(mesaj: string)


 // ======================================================
 // 1. SPLIT
 // ======================================================

 function {:fuel 10} CautaVirgula(s: string, i: nat): nat
     requires i <= |s|
     decreases |s| - i
     ensures i <= CautaVirgula(s, i)
     ensures CautaVirgula(s, i) <= |s|
     ensures CautaVirgula(s, i) < |s| ==>
         s[CautaVirgula(s, i)] == ','
     ensures forall j: nat ::
         i <= j < CautaVirgula(s, i) ==> s[j] != ','
 {
     if i == |s| then
         |s|
     else if s[i] == ',' then
         i
     else
         CautaVirgula(s, i + 1)
 }

 lemma CautaVirgulaPas(s: string, i: nat)
     requires i < |s|
     requires s[i] != ','
     ensures CautaVirgula(s, i) == CautaVirgula(s, i + 1)
 {
 }

 function Split(s: string): seq<string>
     decreases |s|
     ensures |Split(s)| >= 1
     ensures CautaVirgula(s, 0) == |s| ==>
         Split(s) == [s]
     ensures CautaVirgula(s, 0) < |s| ==>
         Split(s) ==
             [s[..CautaVirgula(s, 0)]] +
             Split(s[CautaVirgula(s, 0) + 1..])
 {
     var p := CautaVirgula(s, 0);

     if p == |s| then
         [s]
     else
         [s[..p]] + Split(s[p + 1..])
 }

 lemma SplitAtComma(s: string, p: nat)
     requires p == CautaVirgula(s, 0)
     requires p < |s|
     ensures Split(s) == [s[..p]] + Split(s[p + 1..])
 {
 }


 // ======================================================
 // 2. ESTENUMAR
 // ======================================================

 function EsteCifra(c: char): bool
 {
     c == '0' || c == '1' || c == '2' ||
     c == '3' || c == '4' || c == '5' ||
     c == '6' || c == '7' || c == '8' ||
     c == '9'
 }

 function EsteNumar(s: string): bool
     decreases |s|
 {
     if |s| == 0 then
         false
     else if |s| == 1 then
         EsteCifra(s[0])
     else
         EsteCifra(s[0]) && EsteNumar(s[1..])
 }


 // ======================================================
 // 3. PARSENAT
 // ======================================================

 function Cifra(c: char): nat
 {
     if c == '0' then 0
     else if c == '1' then 1
     else if c == '2' then 2
     else if c == '3' then 3
     else if c == '4' then 4
     else if c == '5' then 5
     else if c == '6' then 6
     else if c == '7' then 7
     else if c == '8' then 8
     else if c == '9' then 9
     else 0
 }

 function {:fuel 10} ValoareNumar(s: string): nat
     decreases |s|
 {
     if |s| == 0 then
         0
     else
         10 * ValoareNumar(s[..|s| - 1]) +
         Cifra(s[|s| - 1])
 }

 function ParseNat(s: string): Rezultat<nat>
     ensures EsteNumar(s) ==>
         ParseNat(s) == Ok(ValoareNumar(s))
     ensures !EsteNumar(s) ==>
         ParseNat(s) == Eroare("Textul nu este un numar natural")
 {
     if EsteNumar(s) then
         Ok(ValoareNumar(s))
     else
         Eroare("Textul nu este un numar natural")
 }


 // ======================================================
 // 4. INDEXNUME
 // Intoarce prima aparitie sau lungimea header-ului.
 // ======================================================

 function IndexNume(
     header: seq<string>,
     nume: string
 ): nat
     decreases |header|
     ensures IndexNume(header, nume) <= |header|
     ensures IndexNume(header, nume) < |header| ==>
         header[IndexNume(header, nume)] == nume
     ensures IndexNume(header, nume) == |header| ==>
         (forall i :: 0 <= i < |header| ==>
             header[i] != nume)
     ensures forall i ::
         0 <= i < IndexNume(header, nume) ==>
             header[i] != nume
 {
     if |header| == 0 then
         0
     else if header[0] == nume then
         0
     else if IndexNume(header[1..], nume) == |header| - 1 then
         |header|
     else
         1 + IndexNume(header[1..], nume)
 }


 // ======================================================
 // 5. FUNCTII AUXILIARE
 // ======================================================

 function CautaInterval(s: string, i: nat): nat
     requires i <= |s|
     decreases |s| - i
     ensures i <= CautaInterval(s, i) <= |s|
     ensures CautaInterval(s, i) < |s| ==>
         s[CautaInterval(s, i)] == '-' ||
         s[CautaInterval(s, i)] == ':'
 {
     if i == |s| then
         |s|
     else if s[i] == '-' || s[i] == ':' then
         i
     else
         CautaInterval(s, i + 1)
 }

 function ContineIndex(
     indici: seq<nat>,
     cautat: nat
 ): bool
     decreases |indici|
     ensures ContineIndex(indici, cautat) <==> cautat in indici
 {
     if |indici| == 0 then
         false
     else
         indici[0] == cautat ||
         ContineIndex(indici[1..], cautat)
 }

 function Interval(a: nat, b: nat): seq<nat>
     requires a <= b
     decreases b - a
     ensures forall i: nat :: i in Interval(a, b) ==> i <= b
 {
     if a == b then
         [a]
     else
         [a] + Interval(a + 1, b)
 }

 function ToateColoanele(n: nat): seq<nat>
     decreases n
     ensures forall i: nat ::
         i in ToateColoanele(n) ==> i < n
 {
     if n == 0 then
         []
     else
         ToateColoanele(n - 1) + [n - 1]
 }


 // ======================================================
 // 6. REZOLVAID
 // ======================================================

 // STIU:
 // - Indexarea interna incepe de la 0.
 // - Fara --zero, utilizatorul numara de la 1.
 // - Cu --zero, utilizatorul numara de la 0.
 //
 // Pentru un nume necunoscut ignorat, returnam
 // Ok(|header|), folosit ca marcaj intern.

 function IndexNumeric(
     header: seq<string>,
     numar: nat,
     zero: bool
 ): Rezultat<nat>
     ensures match IndexNumeric(header, numar, zero)
         case Eroare(mesaj) => true
         case Ok(index) => index < |header|
 {
     if zero then
         if numar < |header| then
             Ok(numar)
         else
             Eroare("Index numeric in afara limitelor")
     else
         if numar >= 1 && numar <= |header| then
             Ok(numar - 1)
         else
             Eroare("Index numeric in afara limitelor")
 }

 function RezolvaId(
     header: seq<string>,
     identificator: string,
     zero: bool,
     ignoreUnknown: bool
 ): Rezultat<nat>
     ensures EsteNumar(identificator) ==>
         RezolvaId(header, identificator, zero, ignoreUnknown) ==
             IndexNumeric(header, ValoareNumar(identificator), zero)
     ensures !EsteNumar(identificator) &&
             IndexNume(header, identificator) < |header| ==>
         RezolvaId(header, identificator, zero, ignoreUnknown) ==
             Ok(IndexNume(header, identificator))
     ensures !EsteNumar(identificator) &&
             IndexNume(header, identificator) == |header| &&
             ignoreUnknown ==>
         RezolvaId(header, identificator, zero, ignoreUnknown) ==
             Ok(|header|)
     ensures !EsteNumar(identificator) &&
             IndexNume(header, identificator) == |header| &&
             !ignoreUnknown ==>
         RezolvaId(header, identificator, zero, ignoreUnknown) ==
             Eroare("Nume de coloana necunoscut")
 {
     if EsteNumar(identificator) then
         IndexNumeric(
             header,
             ValoareNumar(identificator),
             zero
         )
     else
         var pozitie := IndexNume(header, identificator);

         if pozitie < |header| then
             Ok(pozitie)
         else if ignoreUnknown then
             Ok(|header|)
         else
             Eroare("Nume de coloana necunoscut")
 }


 // ======================================================
 // 7. PARSAREA INTERVALELOR
 // Accepta 2-5, 2:5, 3-, -3.
 // ======================================================

 function LimitaInterval(
     header: seq<string>,
     text: string,
     zero: bool
 ): Rezultat<nat>
     ensures match LimitaInterval(header, text, zero)
         case Eroare(mesaj) => true
         case Ok(index) => index < |header|
 {
     if EsteNumar(text) then
         IndexNumeric(
             header,
             ValoareNumar(text),
             zero
         )
     else
         Eroare("Limita intervalului nu este numerica")
 }

 function ParseInterval(
     header: seq<string>,
     text: string,
     separator: nat,
     zero: bool
 ): Rezultat<seq<nat>>
     requires separator < |text|
     ensures match ParseInterval(header, text, separator, zero)
         case Eroare(mesaj) => true
         case Ok(indici) =>
             forall i: nat :: i in indici ==> i < |header|
 {
     var stanga := text[..separator];
     var dreapta := text[separator + 1..];

     var limitaStanga :=
         if separator == 0 then
             Ok(0)
         else
             LimitaInterval(header, stanga, zero);

     var limitaDreapta :=
         if separator + 1 == |text| then
             if |header| == 0 then
                 Eroare("Nu exista coloane")
             else
                 Ok(|header| - 1)
         else
             LimitaInterval(header, dreapta, zero);

     match limitaStanga
     case Eroare(mesaj) =>
         Eroare(mesaj)

     case Ok(a) =>
         match limitaDreapta
         case Eroare(mesaj) =>
             Eroare(mesaj)

         case Ok(b) =>
             if a <= b then
                 Ok(Interval(a, b))
             else
                 Eroare("Limitele intervalului sunt inversate")
 }


 // ======================================================
 // 8. PARSAREA UNUI IDENTIFICATOR
 // ======================================================

 function ParseToken(
     header: seq<string>,
     token: string,
     zero: bool,
     ignoreUnknown: bool
 ): Rezultat<seq<nat>>
     ensures match ParseToken(header, token, zero, ignoreUnknown)
         case Eroare(mesaj) => true
         case Ok(indici) =>
             forall i: nat :: i in indici ==> i < |header|
 {
     var separator := CautaInterval(token, 0);

     if separator == |token| then
         match RezolvaId(
             header,
             token,
             zero,
             ignoreUnknown
         )
         case Eroare(mesaj) =>
             Eroare(mesaj)

         case Ok(index) =>
             if index == |header| then
                 Ok([])
             else
                 Ok([index])
     else
         ParseInterval(
             header,
             token,
             separator,
             zero
         )
 }


 // ======================================================
 // 9. PARSECOLOANE
 // ======================================================

 function {:fuel 10} ParseListaColoane(
     header: seq<string>,
     elemente: seq<string>,
     zero: bool,
     ignoreUnknown: bool
 ): Rezultat<seq<nat>>
     decreases |elemente|
     ensures match ParseListaColoane(header, elemente, zero, ignoreUnknown)
         case Eroare(mesaj) => true
         case Ok(indici) =>
             forall i: nat :: i in indici ==> i < |header|
     ensures |elemente| == 0 ==>
         ParseListaColoane(header, elemente, zero, ignoreUnknown) == Ok([])
     ensures |elemente| > 0 ==>
         ParseListaColoane(header, elemente, zero, ignoreUnknown) ==
             (match ParseToken(header, elemente[0], zero, ignoreUnknown)
              case Eroare(mesaj) => Eroare(mesaj)
              case Ok(prima) =>
                  match ParseListaColoane(
                      header, elemente[1..], zero, ignoreUnknown
                  )
                  case Eroare(mesaj) => Eroare(mesaj)
                  case Ok(restul) => Ok(prima + restul))
 {
     if |elemente| == 0 then
         Ok([])
     else
         match ParseToken(
             header,
             elemente[0],
             zero,
             ignoreUnknown
         )
         case Eroare(mesaj) =>
             Eroare(mesaj)

         case Ok(prima) =>
             match ParseListaColoane(
                 header,
                 elemente[1..],
                 zero,
                 ignoreUnknown
             )
             case Eroare(mesaj) =>
                 Eroare(mesaj)

             case Ok(restul) =>
                 Ok(prima + restul)
 }

 lemma ParseListaPas(
     header: seq<string>,
     elemente: seq<string>,
     zero: bool,
     ignoreUnknown: bool
 )
     requires |elemente| > 0
     ensures ParseListaColoane(header, elemente, zero, ignoreUnknown) ==
         (match ParseToken(header, elemente[0], zero, ignoreUnknown)
          case Eroare(mesaj) => Eroare(mesaj)
          case Ok(prima) =>
              match ParseListaColoane(
                  header, elemente[1..], zero, ignoreUnknown
              )
              case Eroare(mesaj) => Eroare(mesaj)
              case Ok(restul) => Ok(prima + restul))
 {
 }

 predicate IndiciValizi(
     header: seq<string>,
     indici: seq<nat>
 )
 {
     forall i: nat ::
         i in indici ==> i < |header|
 }

 function ParseColoane(
     header: seq<string>,
     text: string,
     zero: bool,
     ignoreUnknown: bool
 ): Rezultat<seq<nat>>
     ensures match ParseColoane(header, text, zero, ignoreUnknown)
         case Eroare(mesaj) => true
         case Ok(indici) => IndiciValizi(header, indici)
     ensures |text| == 0 ==>
         ParseColoane(header, text, zero, ignoreUnknown) ==
             Eroare("Lista de coloane este vida")
     ensures |text| > 0 ==>
         ParseColoane(header, text, zero, ignoreUnknown) ==
             ParseListaColoane(
                 header, Split(text), zero, ignoreUnknown
             )
 {
     if |text| == 0 then
         Eroare("Lista de coloane este vida")
     else
         ParseListaColoane(
             header,
             Split(text),
             zero,
             ignoreUnknown
         )
 }


 // ======================================================
 // 10. PARSAREA EXCLUDERILOR -C
 // Ignora numele necunoscute si indicii invalizi.
 // ======================================================

 function ParseListaExcludere(
     header: seq<string>,
     elemente: seq<string>,
     zero: bool
 ): seq<nat>
     decreases |elemente|
     ensures forall i: nat ::
         i in ParseListaExcludere(header, elemente, zero) ==>
             i < |header|
     ensures |elemente| == 0 ==>
         ParseListaExcludere(header, elemente, zero) == []
     ensures |elemente| > 0 ==>
         ParseListaExcludere(header, elemente, zero) ==
             (match ParseToken(header, elemente[0], zero, true)
              case Eroare(mesaj) =>
                  ParseListaExcludere(
                      header, elemente[1..], zero
                  )
              case Ok(prima) =>
                  prima + ParseListaExcludere(
                      header, elemente[1..], zero
                  ))
 {
     if |elemente| == 0 then
         []
     else
         match ParseToken(
             header,
             elemente[0],
             zero,
             true
         )
         case Eroare(mesaj) =>
             ParseListaExcludere(
                 header,
                 elemente[1..],
                 zero
             )

         case Ok(prima) =>
             prima +
             ParseListaExcludere(
                 header,
                 elemente[1..],
                 zero
             )
 }

 lemma ParseListaExcluderePas(
     header: seq<string>,
     elemente: seq<string>,
     zero: bool
 )
     requires |elemente| > 0
     ensures ParseListaExcludere(header, elemente, zero) ==
         (match ParseToken(header, elemente[0], zero, true)
          case Eroare(mesaj) =>
              ParseListaExcludere(header, elemente[1..], zero)
          case Ok(prima) =>
              prima + ParseListaExcludere(
                  header, elemente[1..], zero
              ))
 {
 }

 function ParseColoaneExcludere(
     header: seq<string>,
     text: string,
     zero: bool
 ): seq<nat>
     ensures forall i: nat ::
         i in ParseColoaneExcludere(header, text, zero) ==>
             i < |header|
     ensures |text| == 0 ==>
         ParseColoaneExcludere(header, text, zero) == []
     ensures |text| > 0 ==>
         ParseColoaneExcludere(header, text, zero) ==
             ParseListaExcludere(header, Split(text), zero)
 {
     if |text| == 0 then
         []
     else
         ParseListaExcludere(
             header,
             Split(text),
             zero
         )
 }


 // ======================================================
 // 11. FILTREAZA
 // Pastreaza ordinea si elimina indicii exclusi.
 // ======================================================

 predicate FiltrareInOrdine(
     selectate: seq<nat>,
     excluse: seq<nat>,
     rezultat: seq<nat>
 )
     decreases |selectate|
 {
     if |selectate| == 0 then
         rezultat == []
     else if selectate[0] in excluse then
         FiltrareInOrdine(selectate[1..], excluse, rezultat)
     else
         |rezultat| > 0 &&
         rezultat[0] == selectate[0] &&
         FiltrareInOrdine(
             selectate[1..],
             excluse,
             rezultat[1..]
         )
 }

 function Filtreaza(
     selectate: seq<nat>,
     excluse: seq<nat>
 ): seq<nat>
     decreases |selectate|
     ensures forall x: nat ::
         x in Filtreaza(selectate, excluse) <==>
         (x in selectate && x !in excluse)
     ensures forall x: nat ::
         x in Filtreaza(selectate, excluse) ==> x in selectate
     ensures FiltrareInOrdine(
         selectate,
         excluse,
         Filtreaza(selectate, excluse)
     )
 {
     if |selectate| == 0 then
         []
     else if ContineIndex(excluse, selectate[0]) then
         Filtreaza(selectate[1..], excluse)
     else
         [selectate[0]] +
         Filtreaza(selectate[1..], excluse)
 }


 // ======================================================
 // 12. APLICAREA OPTIUNILOR -c SI -C
 // ======================================================

 // areSelectie = true daca a fost furnizata -c.
 // areExcludere = true daca a fost furnizata -C.
 //
 // Daca -c lipseste, selectam toate coloanele.
 // -C se aplica dupa -c.

 function AplicaOptiuni(
     header: seq<string>,
     areSelectie: bool,
     textSelectie: string,
     areExcludere: bool,
     textExcludere: string,
     zero: bool,
     ignoreUnknown: bool
 ): Rezultat<seq<nat>>
     ensures match AplicaOptiuni(
         header,
         areSelectie,
         textSelectie,
         areExcludere,
         textExcludere,
         zero,
         ignoreUnknown
     )
         case Eroare(mesaj) => true
         case Ok(indici) => IndiciValizi(header, indici)
 {
     var selectie :=
         if areSelectie then
             ParseColoane(
                 header,
                 textSelectie,
                 zero,
                 ignoreUnknown
             )
         else
             Ok(ToateColoanele(|header|));

     match selectie
     case Eroare(mesaj) =>
         Eroare(mesaj)

     case Ok(indiciSelectati) =>
         if areExcludere then
             Ok(
                 Filtreaza(
                     indiciSelectati,
                     ParseColoaneExcludere(
                         header,
                         textExcludere,
                         zero
                     )
                 )
             )
         else
             Ok(indiciSelectati)
 }


 // ======================================================
 // 13. TESTE SAPTAMANA 1
 // ======================================================

 method test1()
 {
     assert Split("nume") == ["nume"];
     assert Split("") == [""];
     assert Split(",") == ["", ""];
     assert Split(",,") == ["", "", ""];

     assert EsteNumar("0");
     assert EsteNumar("123");
     assert EsteNumar("0005");
     assert !EsteNumar("");
     assert !EsteNumar("12a");
     assert !EsteNumar("abc");
     assert !EsteNumar("-12");

     assert ParseNat("25") == Ok(25);
     assert ParseNat("0") == Ok(0);
     assert ParseNat("300") == Ok(300);
     assert ParseNat("0005") == Ok(5);

     assert ParseNat("") ==
         Eroare("Textul nu este un numar natural");

     assert ParseNat("12a") ==
         Eroare("Textul nu este un numar natural");

     assert IndexNume(
         ["id", "nume", "oras", "varsta"], "id"
     ) == 0;

     assert IndexNume(
         ["id", "nume", "oras", "varsta"], "nume"
     ) == 1;

     assert IndexNume(
         ["id", "nume", "oras", "varsta"], "oras"
     ) == 2;

     assert IndexNume(
         ["id", "nume", "nume"], "nume"
     ) == 1;

     assert IndexNume([], "id") == 0;

     assert IndexNume(
         ["id", "nume", "oras"], "email"
     ) == 3;
 }


 // ======================================================
 // 14. TESTE SAPTAMANA 2
 // ======================================================

 method test2()
 {
     var header := ["id", "nume", "oras", "varsta", "email"];

     // Rezolvare nume.
     assert RezolvaId(
         header, "nume", false, false
     ) == Ok(1);

     // Indexare implicita de la 1.
     assert RezolvaId(
         header, "1", false, false
     ) == Ok(0);

     // Indexare cu --zero.
     assert RezolvaId(
         header, "0", true, false
     ) == Ok(0);

     // Index numeric invalid.
     assert RezolvaId(
         header, "0", false, false
     ) == Eroare("Index numeric in afara limitelor");

     // Index numeric prea mare.
     assert RezolvaId(
         header, "6", false, false
     ) == Eroare("Index numeric in afara limitelor");

     // Nume necunoscut fara ignorare.
     assert RezolvaId(
         header, "telefon", false, false
     ) == Eroare("Nume de coloana necunoscut");

     // Nume necunoscut cu ignorare.
     assert RezolvaId(
         header, "telefon", false, true
     ) == Ok(5);

     // Toate coloanele.
     assert ToateColoanele(5) == [0, 1, 2, 3, 4];

     // Un nume format doar din cifre se interpreteaza ca index.
     var headerCuNumeNumeric := ["3", "id", "oras"];
     assert IndexNume(headerCuNumeNumeric, "3") == 0;
     assert RezolvaId(
         headerCuNumeNumeric, "3", false, false
     ) == Ok(2);
 }

 method testParsingErrors()
 {
     var header := ["id", "nume", "oras", "varsta", "email"];

     // Nume necunoscut ignorat la -c.
     assert ParseToken(header, "telefon", false, true) == Ok([]);

     assert ParseToken(header, "telefon", false, false)
         == Eroare("Nume de coloana necunoscut");

     CautaVirgulaPas("telefon,3", 0);
     CautaVirgulaPas("telefon,3", 1);
     CautaVirgulaPas("telefon,3", 2);
     CautaVirgulaPas("telefon,3", 3);
     CautaVirgulaPas("telefon,3", 4);
     CautaVirgulaPas("telefon,3", 5);
     CautaVirgulaPas("telefon,3", 6);
     assert CautaVirgula("telefon,3", 7) == 7;
     assert CautaVirgula("telefon,3", 0) == 7;
     assert "telefon,3"[..7] == "telefon";
     assert "telefon,3"[8..] == "3";
     SplitAtComma("telefon,3", 7);
     assert Split("3") == ["3"];
     assert Split("telefon,3") == ["telefon", "3"];

     assert CautaVirgula("1,telefon,3", 0) == 1;
     assert "1,telefon,3"[..1] == "1";
     assert "1,telefon,3"[2..] == "telefon,3";
     SplitAtComma("1,telefon,3", 1);
     assert Split("1,telefon,3") == ["1", "telefon", "3"];

     assert ParseToken(header, "1", false, true) == Ok([0]);
     assert ParseToken(header, "3", false, true) == Ok([2]);
     assert ParseListaColoane(
         header, ["3"], false, true
     ) == Ok([2]) by
     {
         assert ParseListaColoane(header, [], false, true) == Ok([]);
         assert [2] + [] == [2];
         ParseListaPas(header, ["3"], false, true);
     }
     assert ParseListaColoane(
         header, ["telefon", "3"], false, true
     ) == Ok([2]) by
     {
         assert ParseToken(header, "telefon", false, true) == Ok([]);
         assert ParseListaColoane(
             header, ["3"], false, true
         ) == Ok([2]);
         assert [] + [2] == [2];
         ParseListaPas(header, ["telefon", "3"], false, true);
     }
     assert ParseListaColoane(
         header, ["1", "telefon", "3"], false, true
     ) == Ok([0, 2]) by
     {
         assert ParseToken(header, "1", false, true) == Ok([0]);
         assert ParseListaColoane(
             header, ["telefon", "3"], false, true
         ) == Ok([2]);
         assert [0] + [2] == [0, 2];
         ParseListaPas(header, ["1", "telefon", "3"], false, true);
     }
     assert ParseColoane(header, "1,telefon,3", false, true)
         == Ok([0, 2]);

     // Nume necunoscut fara ignorare la -c.
     assert ParseColoane(header, "1,telefon,3", false, false)
         == Eroare("Nume de coloana necunoscut");

     // Interval inversat.
     assert ParseColoane(header, "5-2", false, false)
         == Eroare("Limitele intervalului sunt inversate");

     // Lista goala.
     assert ParseColoane(header, "", false, false)
         == Eroare("Lista de coloane este vida");
 }

 method testFiltreaza()
 {
     assert Filtreaza(
         [0, 1, 2, 3, 4],
         [1, 3]
     ) == [0, 2, 4];
     assert Filtreaza([4, 1, 3, 1], [3]) == [4, 1, 1];
 }

 method testOptiuniFaraSelectie()
 {
     var header := ["id", "nume", "oras", "varsta", "email"];
     assert AplicaOptiuni(
         header,
         false,
         "",
         false,
         "",
         false,
         false
     ) == Ok(ToateColoanele(|header|));
 }

 method testOptiuniImplicitCuExcludere()
 {
     var header := ["id", "nume", "oras", "varsta", "email"];
      assert Filtreaza(ToateColoanele(5), [1]) == [0, 2, 3, 4];
     assert AplicaOptiuni(
         header,
         false,
         "",
         true,
         "2,telefon,99",
         false,
         false
      ) == Ok(
          Filtreaza(
              ToateColoanele(|header|),
              ParseColoaneExcludere(
                  header, "2,telefon,99", false
              )
          )
      );
 }

method testParseColoaneExcludere()
{
    var header := ["id", "nume", "oras", "varsta", "email"];

    assert ParseToken(header, "2", false, true) == Ok([1]);
    assert ParseToken(header, "telefon", false, true) == Ok([]);
    assert ParseToken(header, "99", false, true) ==
        Eroare("Index numeric in afara limitelor");

    assert ParseListaExcludere(header, [], false) == [];
    assert ParseListaExcludere(
        header, ["99"], false
    ) == [] by
    {
        assert ParseToken(header, "99", false, true) ==
            Eroare("Index numeric in afara limitelor");
        assert ParseListaExcludere(header, [], false) == [];
        ParseListaExcluderePas(header, ["99"], false);
    }
    assert ParseListaExcludere(
        header, ["telefon", "99"], false
    ) == [] by
    {
        assert ParseToken(header, "telefon", false, true) == Ok([]);
        assert ParseListaExcludere(header, ["99"], false) == [];
        ParseListaExcluderePas(header, ["telefon", "99"], false);
    }
    assert ParseListaExcludere(
        header, ["2", "telefon", "99"], false
    ) == [1] by
    {
        assert ParseToken(header, "2", false, true) == Ok([1]);
        assert ParseListaExcludere(
            header, ["telefon", "99"], false
        ) == [];
        assert [1] + [] == [1];
        ParseListaExcluderePas(header, ["2", "telefon", "99"], false);
    }

    CautaVirgulaPas("telefon,99", 0);
    CautaVirgulaPas("telefon,99", 1);
    CautaVirgulaPas("telefon,99", 2);
    CautaVirgulaPas("telefon,99", 3);
    CautaVirgulaPas("telefon,99", 4);
    CautaVirgulaPas("telefon,99", 5);
    CautaVirgulaPas("telefon,99", 6);
    assert CautaVirgula("telefon,99", 7) == 7;
    assert "telefon,99"[..7] == "telefon";
    assert "telefon,99"[8..] == "99";
    SplitAtComma("telefon,99", 7);
    assert Split("99") == ["99"];
    assert Split("telefon,99") == ["telefon", "99"];

    assert CautaVirgula("2,telefon,99", 0) == 1;
    assert "2,telefon,99"[..1] == "2";
    assert "2,telefon,99"[2..] == "telefon,99";
    SplitAtComma("2,telefon,99", 1);
    assert Split("2,telefon,99") == ["2", "telefon", "99"];

    assert ParseColoaneExcludere(
        header, "2,telefon,99", false
    ) == ParseListaExcludere(
        header, ["2", "telefon", "99"], false
    );
    assert ParseColoaneExcludere(
        header, "2,telefon,99", false
    ) == [1];
}

 method testAplicaOptiuniSelectie()
 {
     var header := ["id", "nume", "oras", "varsta", "email"];

     assert CautaVirgula("1,3-5", 0) == 1;
     assert "1,3-5"[..1] == "1";
     assert "1,3-5"[2..] == "3-5";
     SplitAtComma("1,3-5", 1);
     assert Split("1,3-5") == ["1", "3-5"];

     assert ParseToken(header, "1", false, false) == Ok([0]);
     assert LimitaInterval(header, "3", false) == Ok(2);
     assert LimitaInterval(header, "5", false) == Ok(4);
     assert Interval(2, 4) == [2, 3, 4];
     assert ParseToken(header, "3-5", false, false) ==
         Ok([2, 3, 4]);
     assert ParseListaColoane(
         header, ["3-5"], false, false
     ) == Ok([2, 3, 4]) by
     {
         assert ParseListaColoane(header, [], false, false) == Ok([]);
         assert [2, 3, 4] + [] == [2, 3, 4];
         ParseListaPas(header, ["3-5"], false, false);
     }
     assert ParseListaColoane(
         header, ["1", "3-5"], false, false
     ) == Ok([0, 2, 3, 4]) by
     {
         assert ParseListaColoane(
             header, ["3-5"], false, false
         ) == Ok([2, 3, 4]);
         assert [0] + [2, 3, 4] == [0, 2, 3, 4];
         ParseListaPas(header, ["1", "3-5"], false, false);
     }
     assert ParseColoane(
         header, "1,3-5", false, false
     ) == ParseListaColoane(
         header, Split("1,3-5"), false, false
     );

     assert ParseColoaneExcludere(
         header, "3,telefon,99", false
     ) == [2];
     assert Filtreaza([0, 2, 3, 4], [2]) == [0, 3, 4];
     assert AplicaOptiuni(
         header,
         true,
         "1,3-5",
         true,
         "3,telefon,99",
         false,
         false
     ) == Ok([0, 3, 4]);
 }

 method testParseLista()
 {
     var header := ["id", "nume", "oras", "varsta", "email"];
     assert CautaVirgula("2,id,3-4", 0) == 1;
     assert "2,id,3-4"[..1] == "2";
     assert "2,id,3-4"[2..] == "id,3-4";
     SplitAtComma("2,id,3-4", 1);
     assert Split("id,3-4") == ["id", "3-4"] by
     {
         assert CautaVirgula("id,3-4", 0) == 2;
         assert "id,3-4"[..2] == "id";
         assert "id,3-4"[3..] == "3-4";
         SplitAtComma("id,3-4", 2);
         assert Split("3-4") == ["3-4"];
     }
     assert Split("2,id,3-4") == ["2", "id", "3-4"];
     assert ParseToken(header, "2", false, false) == Ok([1]);
     assert ParseToken(header, "id", false, false) == Ok([0]);
     assert LimitaInterval(header, "3", false) == Ok(2);
     assert LimitaInterval(header, "4", false) == Ok(3);
     assert Interval(2, 3) == [2, 3];
     assert ParseInterval(header, "3-4", 1, false) == Ok([2, 3]);
     assert ParseToken(header, "3-4", false, false) == Ok([2, 3]);
     assert ParseListaColoane(
         header, ["3-4"], false, false
     ) == Ok([2, 3]) by
     {
         assert ParseToken(header, "3-4", false, false) == Ok([2, 3]);
         assert ParseListaColoane(header, [], false, false) == Ok([]);
         assert [2, 3] + [] == [2, 3];
         ParseListaPas(header, ["3-4"], false, false);
     }
     assert ParseListaColoane(
         header, ["id", "3-4"], false, false
     ) == Ok([0, 2, 3]) by
     {
         assert ParseToken(header, "id", false, false) == Ok([0]);
         assert ParseListaColoane(
             header, ["3-4"], false, false
         ) == Ok([2, 3]);
         assert [0] + [2, 3] == [0, 2, 3];
         ParseListaPas(header, ["id", "3-4"], false, false);
     }
     assert ParseListaColoane(
         header, ["2", "id", "3-4"], false, false
     ) == Ok([1, 0, 2, 3]) by
     {
         assert ParseToken(header, "2", false, false) == Ok([1]);
         assert ParseListaColoane(
             header, ["id", "3-4"], false, false
         ) == Ok([0, 2, 3]);
         assert [1] + [0, 2, 3] == [1, 0, 2, 3];
         ParseListaPas(header, ["2", "id", "3-4"], false, false);
     }
     assert ParseColoane(
         header, "2,id,3-4", false, false
     ) == ParseListaColoane(
         header, Split("2,id,3-4"), false, false
     );
 }

 method testParseIntervalColon()
 {
     var header := ["id", "nume", "oras", "varsta", "email"];
      assert LimitaInterval(header, "2", false) == Ok(1);
      assert LimitaInterval(header, "4", false) == Ok(3);
      assert Interval(1, 3) == [1, 2, 3];
      assert ParseInterval(header, "2:4", 1, false) ==
          Ok([1, 2, 3]);
      assert ParseToken(header, "2:4", false, false) ==
          Ok([1, 2, 3]);
      assert Split("2:4") == ["2:4"];
      assert ParseListaColoane(
          header, ["2:4"], false, false
      ) == Ok([1, 2, 3]) by
      {
          assert ParseToken(header, "2:4", false, false) ==
              Ok([1, 2, 3]);
          assert ParseListaColoane(header, [], false, false) ==
              Ok([]);
          assert [1, 2, 3] + [] == [1, 2, 3];
          ParseListaPas(header, ["2:4"], false, false);
      }
      assert ParseColoane(header, "2:4", false, false) ==
          ParseListaColoane(header, ["2:4"], false, false);
 }

 method testParseIntervalOpenRight()
 {
     var header := ["id", "nume", "oras", "varsta", "email"];
      assert LimitaInterval(header, "3", false) == Ok(2);
      assert Interval(2, 4) == [2, 3, 4];
      assert ParseInterval(header, "3-", 1, false) ==
          Ok([2, 3, 4]);
      assert ParseToken(header, "3-", false, false) ==
          Ok([2, 3, 4]);
      assert ParseListaColoane(
          header, ["3-"], false, false
      ) == Ok([2, 3, 4]) by
      {
          assert ParseToken(header, "3-", false, false) ==
              Ok([2, 3, 4]);
          assert ParseListaColoane(header, [], false, false) ==
              Ok([]);
          assert [2, 3, 4] + [] == [2, 3, 4];
          ParseListaPas(header, ["3-"], false, false);
      }
     assert ParseColoane(
         header, "3-", false, false
      ) == ParseListaColoane(
          header, Split("3-"), false, false
      );
 }

 method testParseIntervalOpenLeft()
 {
     var header := ["id", "nume", "oras", "varsta", "email"];
      assert LimitaInterval(header, "3", false) == Ok(2);
      assert Interval(0, 2) == [0, 1, 2];
      assert ParseInterval(header, "-3", 0, false) ==
          Ok([0, 1, 2]);
      assert ParseToken(header, "-3", false, false) ==
          Ok([0, 1, 2]);
      assert ParseListaColoane(
          header, ["-3"], false, false
      ) == Ok([0, 1, 2]) by
      {
          assert ParseToken(header, "-3", false, false) ==
              Ok([0, 1, 2]);
          assert ParseListaColoane(header, [], false, false) ==
              Ok([]);
          assert [0, 1, 2] + [] == [0, 1, 2];
          ParseListaPas(header, ["-3"], false, false);
      }
     assert ParseColoane(
         header, "-3", false, false
      ) == ParseListaColoane(
          header, Split("-3"), false, false
      );
 }

 method testParseZeroBased()
 {
     var header := ["id", "nume", "oras", "varsta", "email"];
      assert ParseToken(header, "0", true, false) == Ok([0]);
      assert LimitaInterval(header, "2", true) == Ok(2);
      assert LimitaInterval(header, "3", true) == Ok(3);
      assert Interval(2, 3) == [2, 3];
      assert ParseInterval(header, "2-3", 1, true) ==
          Ok([2, 3]);
      assert ParseToken(header, "2-3", true, false) ==
          Ok([2, 3]);
     assert ParseListaColoane(
         header, ["2-3"], true, false
     ) == Ok([2, 3]) by
     {
         assert ParseListaColoane(header, [], true, false) == Ok([]);
         assert [2, 3] + [] == [2, 3];
         ParseListaPas(header, ["2-3"], true, false);
     }
     assert ParseListaColoane(
         header, ["0", "2-3"], true, false
     ) == Ok([0, 2, 3]) by
     {
         assert ParseToken(header, "0", true, false) == Ok([0]);
         assert ParseListaColoane(
             header, ["2-3"], true, false
         ) == Ok([2, 3]);
         assert [0] + [2, 3] == [0, 2, 3];
         ParseListaPas(header, ["0", "2-3"], true, false);
     }
     assert ParseColoane(
         header, "0,2-3", true, false
      ) == ParseListaColoane(
          header, Split("0,2-3"), true, false
      );
 }


