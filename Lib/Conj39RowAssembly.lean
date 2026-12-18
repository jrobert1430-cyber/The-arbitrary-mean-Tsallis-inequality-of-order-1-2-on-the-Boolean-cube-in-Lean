import Lib.Conj39Rows
import Lib.Conj39Antipode
import Lib.Conj39RateCertificates

namespace Conj39RowAssembly
open QStab Conj39Rows Conj39KyEnergy Conj39RateCertificates

/-- Every entry must be supplied as a Lean proof for the entire indicated interval. -/
structure Inputs (U : ℝ → ℝ) : Prop where
  witness_0000 : ∀ m : ℝ, (0) ≤ m → m ≤ (3/40) → Witness m (483/800) (-16/125) (15099/4000) (477/250)
  witness_0001 : ∀ m : ℝ, (3/40) ≤ m → m ≤ (17/200) → Witness m (2413/4000) (-113/800) (917/250) (266/125)
  witness_0002 : ∀ m : ℝ, (17/200) ≤ m → m ≤ (21/200) → Witness m (303/500) (-39/250) (1783/500) (9383/4000)
  witness_0003 : ∀ m : ℝ, (21/200) ≤ m → m ≤ (27/200) → Witness m (153/250) (-333/2000) (14049/4000) (9743/4000)
  witness_0004 : ∀ m : ℝ, (27/200) ≤ m → m ≤ (7/40) → Witness m (621/1000) (-713/4000) (3463/1000) (10027/4000)
  witness_0005 : ∀ m : ℝ, (7/40) ≤ m → m ≤ (9/40) → Witness m (1267/2000) (-753/4000) (13759/4000) (977/400)
  witness_0006 : ∀ m : ℝ, (9/40) ≤ m → m ≤ (11/40) → Witness m (651/1000) (-99/500) (1723/500) (579/250)
  witness_0007 : ∀ m : ℝ, (11/40) ≤ m → m ≤ (13/40) → Witness m (2677/4000) (-421/2000) (6861/2000) (551/250)
  witness_0008 : ∀ m : ℝ, (13/40) ≤ m → m ≤ (73/200) → Witness m (691/1000) (-11/50) (433/125) (401/200)
  witness_0009 : ∀ m : ℝ, (73/200) ≤ m → m ≤ (79/200) → Witness m (711/1000) (-229/1000) (349/100) (1867/1000)
  witness_0010 : ∀ m : ℝ, (79/200) ≤ m → m ≤ (17/40) → Witness m (1449/2000) (-961/4000) (2769/800) (3553/2000)
  witness_0011 : ∀ m : ℝ, (17/40) ≤ m → m ≤ (89/200) → Witness m (371/500) (-31/125) (349/100) (1669/1000)
  witness_0012 : ∀ m : ℝ, (89/200) ≤ m → m ≤ (93/200) → Witness m (3009/4000) (-103/400) (2773/800) (6409/4000)
  witness_0013 : ∀ m : ℝ, (93/200) ≤ m → m ≤ (19/40) → Witness m (767/1000) (-131/500) (3503/1000) (389/250)
  witness_0014 : ∀ m : ℝ, (19/40) ≤ m → m ≤ (97/200) → Witness m (773/1000) (-67/250) (3489/1000) (1521/1000)
  witness_0015 : ∀ m : ℝ, (97/200) ≤ m → m ≤ (99/200) → Witness m (3113/4000) (-273/1000) (13903/4000) (297/200)
  witness_0016 : ∀ m : ℝ, (99/200) ≤ m → m ≤ (1/2) → Witness m (393/500) (-69/250) (3497/1000) (361/250)
  witness_0017 : ∀ m : ℝ, (1/2) ≤ m → m ≤ (51/100) → Witness m (784607/1000000) (-280187/1000000) (3444743/1000000) (1426369/1000000)
  margin_0017 : ∀ m : ℝ, (1/2) ≤ m → m ≤ (51/100) → Margin U m (301/100000)
  witness_0018 : ∀ m : ℝ, (51/100) ≤ m → m ≤ (259/500) → Witness m (791931/1000000) (-17783/62500) (172399/50000) (136881/100000)
  margin_0018 : ∀ m : ℝ, (51/100) ≤ m → m ≤ (259/500) → Margin U m (33/10000)
  weight_0018 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (51/100) ≤ E f → E f ≤ (259/500) → W1 f ≤ (489338023729/1000000000000)
  witness_0019 : ∀ m : ℝ, (259/500) ≤ m → m ≤ (263/500) → Witness m (159851/200000) (-72393/250000) (3446229/1000000) (1342787/1000000)
  margin_0019 : ∀ m : ℝ, (259/500) ≤ m → m ≤ (263/500) → Margin U m (89/25000)
  weight_0019 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (259/500) ≤ E f → E f ≤ (263/500) → W1 f ≤ (299276540751321/625000000000000)
  witness_0020 : ∀ m : ℝ, (263/500) ≤ m → m ≤ (267/500) → Witness m (4039/5000) (-294783/1000000) (3448649/1000000) (65897/50000)
  margin_0020 : ∀ m : ℝ, (263/500) ≤ m → m ≤ (267/500) → Margin U m (383/100000)
  weight_0020 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (263/500) ≤ E f → E f ≤ (267/500) → W1 f ≤ (2919085012089/6250000000000)
  witness_0021 : ∀ m : ℝ, (267/500) ≤ m → m ≤ (68/125) → Witness m (163269/200000) (-301067/1000000) (688909/200000) (2499/2000)
  margin_0021 : ∀ m : ℝ, (267/500) ≤ m → m ≤ (68/125) → Margin U m (413/100000)
  weight_0021 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (267/500) ≤ E f → E f ≤ (68/125) → W1 f ≤ (284297468821129/625000000000000)
  witness_0022 : ∀ m : ℝ, (68/125) ≤ m → m ≤ (277/500) → Witness m (826721/1000000) (-9623/31250) (3444629/1000000) (299363/250000)
  margin_0022 : ∀ m : ℝ, (68/125) ≤ m → m ≤ (277/500) → Margin U m (227/50000)
  weight_0022 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (68/125) ≤ E f → E f ≤ (277/500) → W1 f ≤ (68937467573881/156250000000000)
  witness_0023 : ∀ m : ℝ, (277/500) ≤ m → m ≤ (141/250) → Witness m (837097/1000000) (-314953/1000000) (3443877/1000000) (1132139/1000000)
  margin_0023 : ∀ m : ℝ, (277/500) ≤ m → m ≤ (141/250) → Margin U m (1/200)
  weight_0023 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (277/500) ≤ E f → E f ≤ (141/250) → W1 f ≤ (267332735197969/625000000000000)
  witness_0024 : ∀ m : ℝ, (141/250) ≤ m → m ≤ (287/500) → Witness m (169983/200000) (-322757/1000000) (3450897/1000000) (213691/200000)
  margin_0024 : ∀ m : ℝ, (141/250) ≤ m → m ≤ (287/500) → Margin U m (11/2000)
  weight_0024 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (141/250) ≤ E f → E f ≤ (287/500) → W1 f ≤ (645601001049/1562500000000)
  witness_0025 : ∀ m : ℝ, (287/500) ≤ m → m ≤ (293/500) → Witness m (861511/1000000) (-166101/500000) (688193/200000) (985223/1000000)
  margin_0025 : ∀ m : ℝ, (287/500) ≤ m → m ≤ (293/500) → Margin U m (303/50000)
  weight_0025 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (287/500) ≤ E f → E f ≤ (293/500) → W1 f ≤ (996579473410609/2500000000000000)
  witness_0026 : ∀ m : ℝ, (293/500) ≤ m → m ≤ (149/250) → Witness m (17509/20000) (-34083/100000) (3447151/1000000) (36759/40000)
  margin_0026 : ∀ m : ℝ, (293/500) ≤ m → m ≤ (149/250) → Margin U m (681/100000)
  weight_0026 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (293/500) ≤ E f → E f ≤ (149/250) → W1 f ≤ (9595144345609/25000000000000)
  witness_0027 : ∀ m : ℝ, (149/250) ≤ m → m ≤ (303/500) → Witness m (887901/1000000) (-349979/1000000) (430609/125000) (424643/500000)
  margin_0027 : ∀ m : ℝ, (149/250) ≤ m → m ≤ (303/500) → Margin U m (751/100000)
  weight_0027 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (149/250) ≤ E f → E f ≤ (303/500) → W1 f ≤ (231701277297169/625000000000000)
  witness_0028 : ∀ m : ℝ, (303/500) ≤ m → m ≤ (77/125) → Witness m (450551/500000) (-89927/250000) (10759/3125) (389269/500000)
  margin_0028 : ∀ m : ℝ, (303/500) ≤ m → m ≤ (77/125) → Margin U m (207/25000)
  weight_0028 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (303/500) ≤ E f → E f ≤ (77/125) → W1 f ≤ (893758199932521/2500000000000000)
  witness_0029 : ∀ m : ℝ, (77/125) ≤ m → m ≤ (313/500) → Witness m (18287/20000) (-369959/1000000) (859527/250000) (17717/25000)
  margin_0029 : ∀ m : ℝ, (77/125) ≤ m → m ≤ (313/500) → Margin U m (457/50000)
  weight_0029 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (77/125) ≤ E f → E f ≤ (313/500) → W1 f ≤ (13457987631169/39062500000000)
  witness_0030 : ∀ m : ℝ, (313/500) ≤ m → m ≤ (159/250) → Witness m (92799/100000) (-190419/500000) (858107/250000) (632467/1000000)
  margin_0030 : ∀ m : ℝ, (313/500) ≤ m → m ≤ (159/250) → Margin U m (1009/100000)
  weight_0030 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (313/500) ≤ E f → E f ≤ (159/250) → W1 f ≤ (829464134575561/2500000000000000)
  witness_0031 : ∀ m : ℝ, (159/250) ≤ m → m ≤ (323/500) → Witness m (471039/500000) (-196243/500000) (3425319/1000000) (139107/250000)
  margin_0031 : ∀ m : ℝ, (159/250) ≤ m → m ≤ (323/500) → Margin U m (557/50000)
  weight_0031 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (159/250) ≤ E f → E f ≤ (323/500) → W1 f ≤ (199554244618689/625000000000000)
  witness_0032 : ∀ m : ℝ, (323/500) ≤ m → m ≤ (82/125) → Witness m (956059/1000000) (-4049/10000) (3412673/1000000) (10131/20000)
  margin_0032 : ∀ m : ℝ, (323/500) ≤ m → m ≤ (82/125) → Margin U m (123/10000)
  weight_0032 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (323/500) ≤ E f → E f ≤ (82/125) → W1 f ≤ (767569740092401/2500000000000000)
  witness_0033 : ∀ m : ℝ, (82/125) ≤ m → m ≤ (167/250) → Witness m (488111/500000) (-105279/250000) (3407561/1000000) (41719/100000)
  margin_0033 : ∀ m : ℝ, (82/125) ≤ m → m ≤ (167/250) → Margin U m (679/50000)
  weight_0033 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (82/125) ≤ E f → E f ≤ (167/250) → W1 f ≤ (45475507063809/156250000000000)
  witness_0034 : ∀ m : ℝ, (167/250) ≤ m → m ≤ (17/25) → Witness m (99271/100000) (-438031/1000000) (846203/250000) (323997/1000000)
  margin_0034 : ∀ m : ℝ, (167/250) ≤ m → m ≤ (17/25) → Margin U m (153/10000)
  weight_0034 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (167/250) ≤ E f → E f ≤ (17/25) → W1 f ≤ (2711690051841/9765625000000)
  witness_0035 : ∀ m : ℝ, (17/25) ≤ m → m ≤ (173/250) → Witness m (1013469/1000000) (-14279/31250) (210727/62500) (230059/1000000)
  margin_0035 : ∀ m : ℝ, (17/25) ≤ m → m ≤ (173/250) → Margin U m (431/25000)
  weight_0035 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (17/25) ≤ E f → E f ≤ (173/250) → W1 f ≤ (102759354721/390625000000)
  witness_0036 : ∀ m : ℝ, (173/250) ≤ m → m ≤ (88/125) → Witness m (129063/125000) (-238571/500000) (836839/250000) (133527/1000000)
  margin_0036 : ∀ m : ℝ, (173/250) ≤ m → m ≤ (88/125) → Margin U m (971/50000)
  weight_0036 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (173/250) ≤ E f → E f ≤ (88/125) → W1 f ≤ (156162787173121/625000000000000)
  witness_0037 : ∀ m : ℝ, (88/125) ≤ m → m ≤ (357/500) → Witness m (527281/500000) (-61983/125000) (334293/100000) (47027/1000000)
  margin_0037 : ∀ m : ℝ, (88/125) ≤ m → m ≤ (357/500) → Margin U m (547/25000)
  weight_0037 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (88/125) ≤ E f → E f ≤ (357/500) → W1 f ≤ (37030766554681/156250000000000)
  witness_0038 : ∀ m : ℝ, (357/500) ≤ m → m ≤ (181/250) → Witness m (1071217/1000000) (-25759/50000) (3315009/1000000) (0)
  margin_0038 : ∀ m : ℝ, (357/500) ≤ m → m ≤ (181/250) → Margin U m (2417/100000)
  weight_0038 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (357/500) ≤ E f → E f ≤ (181/250) → W1 f ≤ (566342376606601/2500000000000000)
  witness_0039 : ∀ m : ℝ, (181/250) ≤ m → m ≤ (367/500) → Witness m (545063/500000) (-535637/1000000) (657629/200000) (0)
  margin_0039 : ∀ m : ℝ, (181/250) ≤ m → m ≤ (367/500) → Margin U m (2669/100000)
  weight_0039 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (181/250) ≤ E f → E f ≤ (367/500) → W1 f ≤ (134730365090281/625000000000000)
  witness_0040 : ∀ m : ℝ, (367/500) ≤ m → m ≤ (371/500) → Witness m (555107/500000) (-138273/250000) (3278463/1000000) (0)
  margin_0040 : ∀ m : ℝ, (367/500) ≤ m → m ≤ (371/500) → Margin U m (737/25000)
  weight_0040 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (367/500) ≤ E f → E f ≤ (371/500) → W1 f ≤ (8029611993649/39062500000000)
  witness_0041 : ∀ m : ℝ, (371/500) ≤ m → m ≤ (3/4) → Witness m (563073/500000) (-57107/100000) (3253771/1000000) (0)
  margin_0041 : ∀ m : ℝ, (371/500) ≤ m → m ≤ (3/4) → Margin U m (3191/100000)
  weight_0041 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (371/500) ≤ E f → E f ≤ (3/4) → W1 f ≤ (493078501247641/2500000000000000)
  witness_0042 : ∀ m : ℝ, (3/4) ≤ m → m ≤ (379/500) → Witness m (1140987/1000000) (-11797/20000) (805687/250000) (0)
  margin_0042 : ∀ m : ℝ, (3/4) ≤ m → m ≤ (379/500) → Margin U m (1727/50000)
  weight_0042 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (3/4) ≤ E f → E f ≤ (379/500) → W1 f ≤ (18948609/100000000)
  witness_0043 : ∀ m : ℝ, (379/500) ≤ m → m ≤ (383/500) → Witness m (231183/200000) (-121823/200000) (3189417/1000000) (0)
  margin_0043 : ∀ m : ℝ, (379/500) ≤ m → m ≤ (383/500) → Margin U m (3739/100000)
  weight_0043 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (379/500) ≤ E f → E f ≤ (383/500) → W1 f ≤ (7097476763881/39062500000000)
  witness_0044 : ∀ m : ℝ, (383/500) ≤ m → m ≤ (193/250) → Witness m (235201/200000) (-156351/250000) (3186869/1000000) (0)
  margin_0044 : ∀ m : ℝ, (383/500) ≤ m → m ≤ (193/250) → Margin U m (4047/100000)
  weight_0044 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (383/500) ≤ E f → E f ≤ (193/250) → W1 f ≤ (6799541253649/39062500000000)
  witness_0045 : ∀ m : ℝ, (193/250) ≤ m → m ≤ (389/500) → Witness m (1187761/1000000) (-160231/250000) (3159827/1000000) (0)
  margin_0045 : ∀ m : ℝ, (193/250) ≤ m → m ≤ (389/500) → Margin U m (859/20000)
  weight_0045 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (193/250) ≤ E f → E f ≤ (389/500) → W1 f ≤ (1645070455609/9765625000000)
  witness_0046 : ∀ m : ℝ, (389/500) ≤ m → m ≤ (98/125) → Witness m (1201809/1000000) (-657481/1000000) (3136763/1000000) (0)
  margin_0046 : ∀ m : ℝ, (389/500) ≤ m → m ≤ (98/125) → Margin U m (2279/50000)
  weight_0046 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (389/500) ≤ E f → E f ≤ (98/125) → W1 f ≤ (405921071235289/2500000000000000)
  witness_0047 : ∀ m : ℝ, (98/125) ≤ m → m ≤ (79/100) → Witness m (1218729/1000000) (-337671/500000) (31189/10000) (0)
  margin_0047 : ∀ m : ℝ, (98/125) ≤ m → m ≤ (79/100) → Margin U m (2419/50000)
  weight_0047 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (98/125) ≤ E f → E f ≤ (79/100) → W1 f ≤ (974044641969/6250000000000)
  witness_0048 : ∀ m : ℝ, (79/100) ≤ m → m ≤ (199/250) → Witness m (1237661/1000000) (-694001/1000000) (3103961/1000000) (0)
  margin_0048 : ∀ m : ℝ, (79/100) ≤ m → m ≤ (199/250) → Margin U m (2567/50000)
  weight_0048 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (79/100) ≤ E f → E f ≤ (199/250) → W1 f ≤ (596000984121/4000000000000)
  witness_0049 : ∀ m : ℝ, (199/250) ≤ m → m ≤ (401/500) → Witness m (1257019/1000000) (-713311/1000000) (3087699/1000000) (0)
  margin_0049 : ∀ m : ℝ, (199/250) ≤ m → m ≤ (401/500) → Margin U m (5449/100000)
  weight_0049 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (199/250) ≤ E f → E f ≤ (401/500) → W1 f ≤ (3557678764761/25000000000000)
  witness_0050 : ∀ m : ℝ, (401/500) ≤ m → m ≤ (81/100) → Witness m (1282043/1000000) (-744651/1000000) (1529919/500000) (0)
  margin_0050 : ∀ m : ℝ, (401/500) ≤ m → m ≤ (81/100) → Margin U m (5783/100000)
  weight_0050 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (401/500) ≤ E f → E f ≤ (81/100) → W1 f ≤ (338517791715609/2500000000000000)
  witness_0051 : ∀ m : ℝ, (81/100) ≤ m → m ≤ (409/500) → Witness m (332683/250000) (-196327/250000) (3082321/1000000) (0)
  margin_0051 : ∀ m : ℝ, (81/100) ≤ m → m ≤ (409/500) → Margin U m (6261/100000)
  weight_0051 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (81/100) ≤ E f → E f ≤ (409/500) → W1 f ≤ (12302580889/97656250000)
  witness_0052 : ∀ m : ℝ, (409/500) ≤ m → m ≤ (413/500) → Witness m (1374817/1000000) (-829/1000) (771651/250000) (0)
  margin_0052 : ∀ m : ℝ, (409/500) ≤ m → m ≤ (413/500) → Margin U m (339/5000)
  weight_0052 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (409/500) ≤ E f → E f ≤ (413/500) → W1 f ≤ (1154337508801/9765625000000)
  witness_0053 : ∀ m : ℝ, (413/500) ≤ m → m ≤ (417/500) → Witness m (355281/250000) (-877757/1000000) (3087139/1000000) (0)
  margin_0053 : ∀ m : ℝ, (413/500) ≤ m → m ≤ (417/500) → Margin U m (7343/100000)
  weight_0053 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (413/500) ≤ E f → E f ≤ (417/500) → W1 f ≤ (16888042116/152587890625)
  witness_0054 : ∀ m : ℝ, (417/500) ≤ m → m ≤ (421/500) → Witness m (737441/500000) (-929619/1000000) (618951/200000) (0)
  margin_0054 : ∀ m : ℝ, (417/500) ≤ m → m ≤ (421/500) → Margin U m (1591/20000)
  weight_0054 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (417/500) ≤ E f → E f ≤ (421/500) → W1 f ≤ (255059457477561/2500000000000000)
  witness_0055 : ∀ m : ℝ, (421/500) ≤ m → m ≤ (106/125) → Witness m (1523961/1000000) (-484863/500000) (38903/12500) (0)
  margin_0055 : ∀ m : ℝ, (421/500) ≤ m → m ≤ (106/125) → Margin U m (431/5000)
  weight_0055 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (421/500) ≤ E f → E f ≤ (106/125) → W1 f ≤ (236807563433809/2500000000000000)
  witness_0056 : ∀ m : ℝ, (106/125) ≤ m → m ≤ (427/500) → Witness m (195787/125000) (-203371/200000) (3109983/1000000) (0)
  margin_0056 : ∀ m : ℝ, (106/125) ≤ m → m ≤ (427/500) → Margin U m (9157/100000)
  weight_0056 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (106/125) ≤ E f → E f ≤ (427/500) → W1 f ≤ (218323497001/2441406250000)
  witness_0057 : ∀ m : ℝ, (427/500) ≤ m → m ≤ (43/50) → Witness m (1611877/1000000) (-266687/250000) (621653/200000) (0)
  margin_0057 : ∀ m : ℝ, (427/500) ≤ m → m ≤ (43/50) → Margin U m (9729/100000)
  weight_0057 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (427/500) ≤ E f → E f ≤ (43/50) → W1 f ≤ (209851931595289/2500000000000000)
  witness_0058 : ∀ m : ℝ, (43/50) ≤ m → m ≤ (433/500) → Witness m (1661959/1000000) (-224801/200000) (3107421/1000000) (0)
  margin_0058 : ∀ m : ℝ, (43/50) ≤ m → m ≤ (433/500) → Margin U m (517/5000)
  weight_0058 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (43/50) ≤ E f → E f ≤ (433/500) → W1 f ≤ (1967996539609/25000000000000)
  witness_0059 : ∀ m : ℝ, (433/500) ≤ m → m ≤ (871/1000) → Witness m (68377/40000) (-1170881/1000000) (3111749/1000000) (0)
  margin_0059 : ∀ m : ℝ, (433/500) ≤ m → m ≤ (871/1000) → Margin U m (10993/100000)
  weight_0059 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (433/500) ≤ E f → E f ≤ (871/1000) → W1 f ≤ (184166422648849/2500000000000000)
  witness_0060 : ∀ m : ℝ, (871/1000) ≤ m → m ≤ (219/250) → Witness m (1754359/1000000) (-245121/200000) (3106079/1000000) (0)
  margin_0060 : ∀ m : ℝ, (871/1000) ≤ m → m ≤ (219/250) → Margin U m (11571/100000)
  weight_0060 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (871/1000) ≤ E f → E f ≤ (219/250) → W1 f ≤ (695835338873481/10000000000000000)
  witness_0061 : ∀ m : ℝ, (219/250) ≤ m → m ≤ (22/25) → Witness m (1803861/1000000) (-636159/500000) (3121121/1000000) (0)
  margin_0061 : ∀ m : ℝ, (219/250) ≤ m → m ≤ (22/25) → Margin U m (12183/100000)
  weight_0061 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (219/250) ≤ E f → E f ≤ (22/25) → W1 f ≤ (41010562794601/625000000000000)
  witness_0062 : ∀ m : ℝ, (22/25) ≤ m → m ≤ (883/1000) → Witness m (1842151/1000000) (-261247/200000) (1565501/500000) (0)
  margin_0062 : ∀ m : ℝ, (22/25) ≤ m → m ≤ (883/1000) → Margin U m (12699/100000)
  weight_0062 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (22/25) ≤ E f → E f ≤ (883/1000) → W1 f ≤ (390538754761/6250000000000)
  witness_0063 : ∀ m : ℝ, (883/1000) ≤ m → m ≤ (443/500) → Witness m (234521/125000) (-1346713/1000000) (3131001/1000000) (0)
  margin_0063 : ∀ m : ℝ, (883/1000) ≤ m → m ≤ (443/500) → Margin U m (6551/50000)
  weight_0063 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (883/1000) ≤ E f → E f ≤ (443/500) → W1 f ≤ (601024890924481/10000000000000000)
  witness_0064 : ∀ m : ℝ, (443/500) ≤ m → m ≤ (889/1000) → Witness m (1906207/1000000) (-692779/500000) (3122003/1000000) (0)
  margin_0064 : ∀ m : ℝ, (443/500) ≤ m → m ≤ (889/1000) → Margin U m (13519/100000)
  weight_0064 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (443/500) ≤ E f → E f ≤ (889/1000) → W1 f ≤ (144412831461721/2500000000000000)
  witness_0065 : ∀ m : ℝ, (889/1000) ≤ m → m ≤ (223/250) → Witness m (972477/500000) (-1432303/1000000) (3124721/1000000) (0)
  margin_0065 : ∀ m : ℝ, (889/1000) ≤ m → m ≤ (223/250) → Margin U m (13951/100000)
  weight_0065 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (889/1000) ≤ E f → E f ≤ (223/250) → W1 f ≤ (554741312384809/10000000000000000)
  witness_0066 : ∀ m : ℝ, (223/250) ≤ m → m ≤ (447/500) → Witness m (1979569/1000000) (-91139/62500) (1569439/500000) (0)
  margin_0066 : ∀ m : ℝ, (223/250) ≤ m → m ≤ (447/500) → Margin U m (14399/100000)
  weight_0066 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (223/250) ≤ E f → E f ≤ (447/500) → W1 f ≤ (33268428158641/625000000000000)
  witness_0067 : ∀ m : ℝ, (447/500) ≤ m → m ≤ (112/125) → Witness m (2005797/1000000) (-745463/500000) (3138259/1000000) (0)
  margin_0067 : ∀ m : ℝ, (447/500) ≤ m → m ≤ (112/125) → Margin U m (3677/25000)
  weight_0067 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (447/500) ≤ E f → E f ≤ (112/125) → W1 f ≤ (129397017828961/2500000000000000)
  witness_0068 : ∀ m : ℝ, (112/125) ≤ m → m ≤ (449/500) → Witness m (2031607/1000000) (-1520949/1000000) (783921/250000) (0)
  margin_0068 : ∀ m : ℝ, (112/125) ≤ m → m ≤ (449/500) → Margin U m (15023/100000)
  weight_0068 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (112/125) ≤ E f → E f ≤ (449/500) → W1 f ≤ (78312104649/1562500000000)
  witness_0069 : ∀ m : ℝ, (449/500) ≤ m → m ≤ (899/1000) → Witness m (2055663/1000000) (-382101/250000) (3150999/1000000) (0)
  margin_0069 : ∀ m : ℝ, (449/500) ≤ m → m ≤ (899/1000) → Margin U m (15347/100000)
  weight_0069 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (449/500) ≤ E f → E f ≤ (899/1000) → W1 f ≤ (4849891849009/100000000000000)
  witness_0070 : ∀ m : ℝ, (899/1000) ≤ m → m ≤ (9/10) → Witness m (2069917/1000000) (-1544401/1000000) (126033/40000) (0)
  margin_0070 : ∀ m : ℝ, (899/1000) ≤ m → m ≤ (9/10) → Margin U m (1939/12500)
  weight_0070 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (899/1000) ≤ E f → E f ≤ (9/10) → W1 f ≤ (19079397792009/400000000000000)

private theorem row_0000 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (_hf : IsBoolean f) (hw : W1 f < 0.925)
    (hl : (0) ≤ E f) (hh : E f ≤ (3/40)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (483/800), (-16/125), (0), (37/40), (15099/4000), (477/250), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [hw], inputs.witness_0000 _ hl hh, poly_0000⟩

private theorem row_0001 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (_hf : IsBoolean f) (hw : W1 f < 0.925)
    (hl : (3/40) ≤ E f) (hh : E f ≤ (17/200)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (2413/4000), (-113/800), (3/40), (37/40), (917/250), (266/125), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [hw], inputs.witness_0001 _ hl hh, poly_0001⟩

private theorem row_0002 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (17/200) ≤ E f) (hh : E f ≤ (21/200)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (303/500), (-39/250), (17/200), (183/200), (1783/500), (9383/4000), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0002 _ hl hh, poly_0002⟩

private theorem row_0003 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (21/200) ≤ E f) (hh : E f ≤ (27/200)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (153/250), (-333/2000), (21/200), (179/200), (14049/4000), (9743/4000), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0003 _ hl hh, poly_0003⟩

private theorem row_0004 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (27/200) ≤ E f) (hh : E f ≤ (7/40)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (621/1000), (-713/4000), (27/200), (173/200), (3463/1000), (10027/4000), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0004 _ hl hh, poly_0004⟩

private theorem row_0005 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (7/40) ≤ E f) (hh : E f ≤ (9/40)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (1267/2000), (-753/4000), (7/40), (33/40), (13759/4000), (977/400), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0005 _ hl hh, poly_0005⟩

private theorem row_0006 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (9/40) ≤ E f) (hh : E f ≤ (11/40)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (651/1000), (-99/500), (9/40), (31/40), (1723/500), (579/250), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0006 _ hl hh, poly_0006⟩

private theorem row_0007 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (11/40) ≤ E f) (hh : E f ≤ (13/40)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (2677/4000), (-421/2000), (11/40), (29/40), (6861/2000), (551/250), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0007 _ hl hh, poly_0007⟩

private theorem row_0008 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (13/40) ≤ E f) (hh : E f ≤ (73/200)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (691/1000), (-11/50), (13/40), (27/40), (433/125), (401/200), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0008 _ hl hh, poly_0008⟩

private theorem row_0009 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (73/200) ≤ E f) (hh : E f ≤ (79/200)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (711/1000), (-229/1000), (73/200), (127/200), (349/100), (1867/1000), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0009 _ hl hh, poly_0009⟩

private theorem row_0010 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (79/200) ≤ E f) (hh : E f ≤ (17/40)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (1449/2000), (-961/4000), (79/200), (121/200), (2769/800), (3553/2000), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0010 _ hl hh, poly_0010⟩

private theorem row_0011 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (17/40) ≤ E f) (hh : E f ≤ (89/200)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (371/500), (-31/125), (17/40), (23/40), (349/100), (1669/1000), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0011 _ hl hh, poly_0011⟩

private theorem row_0012 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (89/200) ≤ E f) (hh : E f ≤ (93/200)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (3009/4000), (-103/400), (89/200), (111/200), (2773/800), (6409/4000), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0012 _ hl hh, poly_0012⟩

private theorem row_0013 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (93/200) ≤ E f) (hh : E f ≤ (19/40)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (767/1000), (-131/500), (93/200), (107/200), (3503/1000), (389/250), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0013 _ hl hh, poly_0013⟩

private theorem row_0014 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (19/40) ≤ E f) (hh : E f ≤ (97/200)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (773/1000), (-67/250), (19/40), (21/40), (3489/1000), (1521/1000), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0014 _ hl hh, poly_0014⟩

private theorem row_0015 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (97/200) ≤ E f) (hh : E f ≤ (99/200)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (3113/4000), (-273/1000), (97/200), (103/200), (13903/4000), (297/200), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0015 _ hl hh, poly_0015⟩

private theorem row_0016 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (99/200) ≤ E f) (hh : E f ≤ (1/2)) : HasRow U (E f) (W1 f) := by
  exact ⟨(0), (393/500), (-69/250), (99/200), (101/200), (3497/1000), (361/250), by norm_num, Or.inl rfl,
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0016 _ hl hh, poly_0016⟩

private theorem row_0017 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (1/2) ≤ E f) (hh : E f ≤ (51/100)) : HasRow U (E f) (W1 f) := by
  exact ⟨(301/100000), (784607/1000000), (-280187/1000000), (1/2), (1/2), (3444743/1000000), (1426369/1000000), by norm_num, Or.inr (inputs.margin_0017 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    by linarith only [Conj39Antipode.weight_le hf, le_abs_self (E f), hl], inputs.witness_0017 _ hl hh, poly_0017⟩

private theorem row_0018 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (51/100) ≤ E f) (hh : E f ≤ (259/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(33/10000), (791931/1000000), (-17783/62500), (51/100), (489338023729/1000000000000), (172399/50000), (136881/100000), by norm_num, Or.inr (inputs.margin_0018 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0018 hf hl hh, inputs.witness_0018 _ hl hh, poly_0018⟩

private theorem row_0019 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (259/500) ≤ E f) (hh : E f ≤ (263/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(89/25000), (159851/200000), (-72393/250000), (259/500), (299276540751321/625000000000000), (3446229/1000000), (1342787/1000000), by norm_num, Or.inr (inputs.margin_0019 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0019 hf hl hh, inputs.witness_0019 _ hl hh, poly_0019⟩

private theorem row_0020 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (263/500) ≤ E f) (hh : E f ≤ (267/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(383/100000), (4039/5000), (-294783/1000000), (263/500), (2919085012089/6250000000000), (3448649/1000000), (65897/50000), by norm_num, Or.inr (inputs.margin_0020 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0020 hf hl hh, inputs.witness_0020 _ hl hh, poly_0020⟩

private theorem row_0021 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (267/500) ≤ E f) (hh : E f ≤ (68/125)) : HasRow U (E f) (W1 f) := by
  exact ⟨(413/100000), (163269/200000), (-301067/1000000), (267/500), (284297468821129/625000000000000), (688909/200000), (2499/2000), by norm_num, Or.inr (inputs.margin_0021 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0021 hf hl hh, inputs.witness_0021 _ hl hh, poly_0021⟩

private theorem row_0022 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (68/125) ≤ E f) (hh : E f ≤ (277/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(227/50000), (826721/1000000), (-9623/31250), (68/125), (68937467573881/156250000000000), (3444629/1000000), (299363/250000), by norm_num, Or.inr (inputs.margin_0022 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0022 hf hl hh, inputs.witness_0022 _ hl hh, poly_0022⟩

private theorem row_0023 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (277/500) ≤ E f) (hh : E f ≤ (141/250)) : HasRow U (E f) (W1 f) := by
  exact ⟨(1/200), (837097/1000000), (-314953/1000000), (277/500), (267332735197969/625000000000000), (3443877/1000000), (1132139/1000000), by norm_num, Or.inr (inputs.margin_0023 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0023 hf hl hh, inputs.witness_0023 _ hl hh, poly_0023⟩

private theorem row_0024 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (141/250) ≤ E f) (hh : E f ≤ (287/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(11/2000), (169983/200000), (-322757/1000000), (141/250), (645601001049/1562500000000), (3450897/1000000), (213691/200000), by norm_num, Or.inr (inputs.margin_0024 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0024 hf hl hh, inputs.witness_0024 _ hl hh, poly_0024⟩

private theorem row_0025 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (287/500) ≤ E f) (hh : E f ≤ (293/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(303/50000), (861511/1000000), (-166101/500000), (287/500), (996579473410609/2500000000000000), (688193/200000), (985223/1000000), by norm_num, Or.inr (inputs.margin_0025 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0025 hf hl hh, inputs.witness_0025 _ hl hh, poly_0025⟩

private theorem row_0026 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (293/500) ≤ E f) (hh : E f ≤ (149/250)) : HasRow U (E f) (W1 f) := by
  exact ⟨(681/100000), (17509/20000), (-34083/100000), (293/500), (9595144345609/25000000000000), (3447151/1000000), (36759/40000), by norm_num, Or.inr (inputs.margin_0026 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0026 hf hl hh, inputs.witness_0026 _ hl hh, poly_0026⟩

private theorem row_0027 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (149/250) ≤ E f) (hh : E f ≤ (303/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(751/100000), (887901/1000000), (-349979/1000000), (149/250), (231701277297169/625000000000000), (430609/125000), (424643/500000), by norm_num, Or.inr (inputs.margin_0027 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0027 hf hl hh, inputs.witness_0027 _ hl hh, poly_0027⟩

private theorem row_0028 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (303/500) ≤ E f) (hh : E f ≤ (77/125)) : HasRow U (E f) (W1 f) := by
  exact ⟨(207/25000), (450551/500000), (-89927/250000), (303/500), (893758199932521/2500000000000000), (10759/3125), (389269/500000), by norm_num, Or.inr (inputs.margin_0028 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0028 hf hl hh, inputs.witness_0028 _ hl hh, poly_0028⟩

private theorem row_0029 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (77/125) ≤ E f) (hh : E f ≤ (313/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(457/50000), (18287/20000), (-369959/1000000), (77/125), (13457987631169/39062500000000), (859527/250000), (17717/25000), by norm_num, Or.inr (inputs.margin_0029 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0029 hf hl hh, inputs.witness_0029 _ hl hh, poly_0029⟩

private theorem row_0030 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (313/500) ≤ E f) (hh : E f ≤ (159/250)) : HasRow U (E f) (W1 f) := by
  exact ⟨(1009/100000), (92799/100000), (-190419/500000), (313/500), (829464134575561/2500000000000000), (858107/250000), (632467/1000000), by norm_num, Or.inr (inputs.margin_0030 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0030 hf hl hh, inputs.witness_0030 _ hl hh, poly_0030⟩

private theorem row_0031 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (159/250) ≤ E f) (hh : E f ≤ (323/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(557/50000), (471039/500000), (-196243/500000), (159/250), (199554244618689/625000000000000), (3425319/1000000), (139107/250000), by norm_num, Or.inr (inputs.margin_0031 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0031 hf hl hh, inputs.witness_0031 _ hl hh, poly_0031⟩

private theorem row_0032 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (323/500) ≤ E f) (hh : E f ≤ (82/125)) : HasRow U (E f) (W1 f) := by
  exact ⟨(123/10000), (956059/1000000), (-4049/10000), (323/500), (767569740092401/2500000000000000), (3412673/1000000), (10131/20000), by norm_num, Or.inr (inputs.margin_0032 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0032 hf hl hh, inputs.witness_0032 _ hl hh, poly_0032⟩

private theorem row_0033 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (82/125) ≤ E f) (hh : E f ≤ (167/250)) : HasRow U (E f) (W1 f) := by
  exact ⟨(679/50000), (488111/500000), (-105279/250000), (82/125), (45475507063809/156250000000000), (3407561/1000000), (41719/100000), by norm_num, Or.inr (inputs.margin_0033 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0033 hf hl hh, inputs.witness_0033 _ hl hh, poly_0033⟩

private theorem row_0034 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (167/250) ≤ E f) (hh : E f ≤ (17/25)) : HasRow U (E f) (W1 f) := by
  exact ⟨(153/10000), (99271/100000), (-438031/1000000), (167/250), (2711690051841/9765625000000), (846203/250000), (323997/1000000), by norm_num, Or.inr (inputs.margin_0034 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0034 hf hl hh, inputs.witness_0034 _ hl hh, poly_0034⟩

private theorem row_0035 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (17/25) ≤ E f) (hh : E f ≤ (173/250)) : HasRow U (E f) (W1 f) := by
  exact ⟨(431/25000), (1013469/1000000), (-14279/31250), (17/25), (102759354721/390625000000), (210727/62500), (230059/1000000), by norm_num, Or.inr (inputs.margin_0035 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0035 hf hl hh, inputs.witness_0035 _ hl hh, poly_0035⟩

private theorem row_0036 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (173/250) ≤ E f) (hh : E f ≤ (88/125)) : HasRow U (E f) (W1 f) := by
  exact ⟨(971/50000), (129063/125000), (-238571/500000), (173/250), (156162787173121/625000000000000), (836839/250000), (133527/1000000), by norm_num, Or.inr (inputs.margin_0036 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0036 hf hl hh, inputs.witness_0036 _ hl hh, poly_0036⟩

private theorem row_0037 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (88/125) ≤ E f) (hh : E f ≤ (357/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(547/25000), (527281/500000), (-61983/125000), (88/125), (37030766554681/156250000000000), (334293/100000), (47027/1000000), by norm_num, Or.inr (inputs.margin_0037 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0037 hf hl hh, inputs.witness_0037 _ hl hh, poly_0037⟩

private theorem row_0038 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (357/500) ≤ E f) (hh : E f ≤ (181/250)) : HasRow U (E f) (W1 f) := by
  exact ⟨(2417/100000), (1071217/1000000), (-25759/50000), (357/500), (566342376606601/2500000000000000), (3315009/1000000), (0), by norm_num, Or.inr (inputs.margin_0038 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0038 hf hl hh, inputs.witness_0038 _ hl hh, poly_0038⟩

private theorem row_0039 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (181/250) ≤ E f) (hh : E f ≤ (367/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(2669/100000), (545063/500000), (-535637/1000000), (181/250), (134730365090281/625000000000000), (657629/200000), (0), by norm_num, Or.inr (inputs.margin_0039 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0039 hf hl hh, inputs.witness_0039 _ hl hh, poly_0039⟩

private theorem row_0040 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (367/500) ≤ E f) (hh : E f ≤ (371/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(737/25000), (555107/500000), (-138273/250000), (367/500), (8029611993649/39062500000000), (3278463/1000000), (0), by norm_num, Or.inr (inputs.margin_0040 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0040 hf hl hh, inputs.witness_0040 _ hl hh, poly_0040⟩

private theorem row_0041 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (371/500) ≤ E f) (hh : E f ≤ (3/4)) : HasRow U (E f) (W1 f) := by
  exact ⟨(3191/100000), (563073/500000), (-57107/100000), (371/500), (493078501247641/2500000000000000), (3253771/1000000), (0), by norm_num, Or.inr (inputs.margin_0041 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0041 hf hl hh, inputs.witness_0041 _ hl hh, poly_0041⟩

private theorem row_0042 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (3/4) ≤ E f) (hh : E f ≤ (379/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(1727/50000), (1140987/1000000), (-11797/20000), (3/4), (18948609/100000000), (805687/250000), (0), by norm_num, Or.inr (inputs.margin_0042 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0042 hf hl hh, inputs.witness_0042 _ hl hh, poly_0042⟩

private theorem row_0043 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (379/500) ≤ E f) (hh : E f ≤ (383/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(3739/100000), (231183/200000), (-121823/200000), (379/500), (7097476763881/39062500000000), (3189417/1000000), (0), by norm_num, Or.inr (inputs.margin_0043 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0043 hf hl hh, inputs.witness_0043 _ hl hh, poly_0043⟩

private theorem row_0044 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (383/500) ≤ E f) (hh : E f ≤ (193/250)) : HasRow U (E f) (W1 f) := by
  exact ⟨(4047/100000), (235201/200000), (-156351/250000), (383/500), (6799541253649/39062500000000), (3186869/1000000), (0), by norm_num, Or.inr (inputs.margin_0044 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0044 hf hl hh, inputs.witness_0044 _ hl hh, poly_0044⟩

private theorem row_0045 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (193/250) ≤ E f) (hh : E f ≤ (389/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(859/20000), (1187761/1000000), (-160231/250000), (193/250), (1645070455609/9765625000000), (3159827/1000000), (0), by norm_num, Or.inr (inputs.margin_0045 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0045 hf hl hh, inputs.witness_0045 _ hl hh, poly_0045⟩

private theorem row_0046 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (389/500) ≤ E f) (hh : E f ≤ (98/125)) : HasRow U (E f) (W1 f) := by
  exact ⟨(2279/50000), (1201809/1000000), (-657481/1000000), (389/500), (405921071235289/2500000000000000), (3136763/1000000), (0), by norm_num, Or.inr (inputs.margin_0046 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0046 hf hl hh, inputs.witness_0046 _ hl hh, poly_0046⟩

private theorem row_0047 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (98/125) ≤ E f) (hh : E f ≤ (79/100)) : HasRow U (E f) (W1 f) := by
  exact ⟨(2419/50000), (1218729/1000000), (-337671/500000), (98/125), (974044641969/6250000000000), (31189/10000), (0), by norm_num, Or.inr (inputs.margin_0047 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0047 hf hl hh, inputs.witness_0047 _ hl hh, poly_0047⟩

private theorem row_0048 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (79/100) ≤ E f) (hh : E f ≤ (199/250)) : HasRow U (E f) (W1 f) := by
  exact ⟨(2567/50000), (1237661/1000000), (-694001/1000000), (79/100), (596000984121/4000000000000), (3103961/1000000), (0), by norm_num, Or.inr (inputs.margin_0048 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0048 hf hl hh, inputs.witness_0048 _ hl hh, poly_0048⟩

private theorem row_0049 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (199/250) ≤ E f) (hh : E f ≤ (401/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(5449/100000), (1257019/1000000), (-713311/1000000), (199/250), (3557678764761/25000000000000), (3087699/1000000), (0), by norm_num, Or.inr (inputs.margin_0049 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0049 hf hl hh, inputs.witness_0049 _ hl hh, poly_0049⟩

private theorem row_0050 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (401/500) ≤ E f) (hh : E f ≤ (81/100)) : HasRow U (E f) (W1 f) := by
  exact ⟨(5783/100000), (1282043/1000000), (-744651/1000000), (401/500), (338517791715609/2500000000000000), (1529919/500000), (0), by norm_num, Or.inr (inputs.margin_0050 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0050 hf hl hh, inputs.witness_0050 _ hl hh, poly_0050⟩

private theorem row_0051 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (81/100) ≤ E f) (hh : E f ≤ (409/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(6261/100000), (332683/250000), (-196327/250000), (81/100), (12302580889/97656250000), (3082321/1000000), (0), by norm_num, Or.inr (inputs.margin_0051 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0051 hf hl hh, inputs.witness_0051 _ hl hh, poly_0051⟩

private theorem row_0052 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (409/500) ≤ E f) (hh : E f ≤ (413/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(339/5000), (1374817/1000000), (-829/1000), (409/500), (1154337508801/9765625000000), (771651/250000), (0), by norm_num, Or.inr (inputs.margin_0052 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0052 hf hl hh, inputs.witness_0052 _ hl hh, poly_0052⟩

private theorem row_0053 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (413/500) ≤ E f) (hh : E f ≤ (417/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(7343/100000), (355281/250000), (-877757/1000000), (413/500), (16888042116/152587890625), (3087139/1000000), (0), by norm_num, Or.inr (inputs.margin_0053 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0053 hf hl hh, inputs.witness_0053 _ hl hh, poly_0053⟩

private theorem row_0054 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (417/500) ≤ E f) (hh : E f ≤ (421/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(1591/20000), (737441/500000), (-929619/1000000), (417/500), (255059457477561/2500000000000000), (618951/200000), (0), by norm_num, Or.inr (inputs.margin_0054 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0054 hf hl hh, inputs.witness_0054 _ hl hh, poly_0054⟩

private theorem row_0055 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (421/500) ≤ E f) (hh : E f ≤ (106/125)) : HasRow U (E f) (W1 f) := by
  exact ⟨(431/5000), (1523961/1000000), (-484863/500000), (421/500), (236807563433809/2500000000000000), (38903/12500), (0), by norm_num, Or.inr (inputs.margin_0055 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0055 hf hl hh, inputs.witness_0055 _ hl hh, poly_0055⟩

private theorem row_0056 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (106/125) ≤ E f) (hh : E f ≤ (427/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(9157/100000), (195787/125000), (-203371/200000), (106/125), (218323497001/2441406250000), (3109983/1000000), (0), by norm_num, Or.inr (inputs.margin_0056 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0056 hf hl hh, inputs.witness_0056 _ hl hh, poly_0056⟩

private theorem row_0057 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (427/500) ≤ E f) (hh : E f ≤ (43/50)) : HasRow U (E f) (W1 f) := by
  exact ⟨(9729/100000), (1611877/1000000), (-266687/250000), (427/500), (209851931595289/2500000000000000), (621653/200000), (0), by norm_num, Or.inr (inputs.margin_0057 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0057 hf hl hh, inputs.witness_0057 _ hl hh, poly_0057⟩

private theorem row_0058 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (43/50) ≤ E f) (hh : E f ≤ (433/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(517/5000), (1661959/1000000), (-224801/200000), (43/50), (1967996539609/25000000000000), (3107421/1000000), (0), by norm_num, Or.inr (inputs.margin_0058 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0058 hf hl hh, inputs.witness_0058 _ hl hh, poly_0058⟩

private theorem row_0059 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (433/500) ≤ E f) (hh : E f ≤ (871/1000)) : HasRow U (E f) (W1 f) := by
  exact ⟨(10993/100000), (68377/40000), (-1170881/1000000), (433/500), (184166422648849/2500000000000000), (3111749/1000000), (0), by norm_num, Or.inr (inputs.margin_0059 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0059 hf hl hh, inputs.witness_0059 _ hl hh, poly_0059⟩

private theorem row_0060 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (871/1000) ≤ E f) (hh : E f ≤ (219/250)) : HasRow U (E f) (W1 f) := by
  exact ⟨(11571/100000), (1754359/1000000), (-245121/200000), (871/1000), (695835338873481/10000000000000000), (3106079/1000000), (0), by norm_num, Or.inr (inputs.margin_0060 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0060 hf hl hh, inputs.witness_0060 _ hl hh, poly_0060⟩

private theorem row_0061 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (219/250) ≤ E f) (hh : E f ≤ (22/25)) : HasRow U (E f) (W1 f) := by
  exact ⟨(12183/100000), (1803861/1000000), (-636159/500000), (219/250), (41010562794601/625000000000000), (3121121/1000000), (0), by norm_num, Or.inr (inputs.margin_0061 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0061 hf hl hh, inputs.witness_0061 _ hl hh, poly_0061⟩

private theorem row_0062 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (22/25) ≤ E f) (hh : E f ≤ (883/1000)) : HasRow U (E f) (W1 f) := by
  exact ⟨(12699/100000), (1842151/1000000), (-261247/200000), (22/25), (390538754761/6250000000000), (1565501/500000), (0), by norm_num, Or.inr (inputs.margin_0062 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0062 hf hl hh, inputs.witness_0062 _ hl hh, poly_0062⟩

private theorem row_0063 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (883/1000) ≤ E f) (hh : E f ≤ (443/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(6551/50000), (234521/125000), (-1346713/1000000), (883/1000), (601024890924481/10000000000000000), (3131001/1000000), (0), by norm_num, Or.inr (inputs.margin_0063 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0063 hf hl hh, inputs.witness_0063 _ hl hh, poly_0063⟩

private theorem row_0064 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (443/500) ≤ E f) (hh : E f ≤ (889/1000)) : HasRow U (E f) (W1 f) := by
  exact ⟨(13519/100000), (1906207/1000000), (-692779/500000), (443/500), (144412831461721/2500000000000000), (3122003/1000000), (0), by norm_num, Or.inr (inputs.margin_0064 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0064 hf hl hh, inputs.witness_0064 _ hl hh, poly_0064⟩

private theorem row_0065 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (889/1000) ≤ E f) (hh : E f ≤ (223/250)) : HasRow U (E f) (W1 f) := by
  exact ⟨(13951/100000), (972477/500000), (-1432303/1000000), (889/1000), (554741312384809/10000000000000000), (3124721/1000000), (0), by norm_num, Or.inr (inputs.margin_0065 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0065 hf hl hh, inputs.witness_0065 _ hl hh, poly_0065⟩

private theorem row_0066 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (223/250) ≤ E f) (hh : E f ≤ (447/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(14399/100000), (1979569/1000000), (-91139/62500), (223/250), (33268428158641/625000000000000), (1569439/500000), (0), by norm_num, Or.inr (inputs.margin_0066 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0066 hf hl hh, inputs.witness_0066 _ hl hh, poly_0066⟩

private theorem row_0067 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (447/500) ≤ E f) (hh : E f ≤ (112/125)) : HasRow U (E f) (W1 f) := by
  exact ⟨(3677/25000), (2005797/1000000), (-745463/500000), (447/500), (129397017828961/2500000000000000), (3138259/1000000), (0), by norm_num, Or.inr (inputs.margin_0067 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0067 hf hl hh, inputs.witness_0067 _ hl hh, poly_0067⟩

private theorem row_0068 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (112/125) ≤ E f) (hh : E f ≤ (449/500)) : HasRow U (E f) (W1 f) := by
  exact ⟨(15023/100000), (2031607/1000000), (-1520949/1000000), (112/125), (78312104649/1562500000000), (783921/250000), (0), by norm_num, Or.inr (inputs.margin_0068 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0068 hf hl hh, inputs.witness_0068 _ hl hh, poly_0068⟩

private theorem row_0069 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (449/500) ≤ E f) (hh : E f ≤ (899/1000)) : HasRow U (E f) (W1 f) := by
  exact ⟨(15347/100000), (2055663/1000000), (-382101/250000), (449/500), (4849891849009/100000000000000), (3150999/1000000), (0), by norm_num, Or.inr (inputs.margin_0069 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0069 hf hl hh, inputs.witness_0069 _ hl hh, poly_0069⟩

private theorem row_0070 {U : ℝ → ℝ} (inputs : Inputs U)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (_hw : W1 f < 0.925)
    (hl : (899/1000) ≤ E f) (hh : E f ≤ (9/10)) : HasRow U (E f) (W1 f) := by
  exact ⟨(1939/12500), (2069917/1000000), (-1544401/1000000), (899/1000), (19079397792009/400000000000000), (126033/40000), (0), by norm_num, Or.inr (inputs.margin_0070 _ hl hh),
    by norm_num, by norm_num, by norm_num, pow_le_pow_left₀ (by norm_num) hl 2,
    inputs.weight_0070 hf hl hh, inputs.witness_0070 _ hl hh, poly_0070⟩

set_option maxHeartbeats 4000000 in
theorem cover {U : ℝ → ℝ} (inputs : Inputs U) : Cover U := by
  intro n _ f hf _ h0 h9 hw
  rcases le_total (E f) (17/25) with h35|h35
  · rcases le_total (E f) (1/2) with h17|h17
    · rcases le_total (E f) (13/40) with h8|h8
      · rcases le_total (E f) (27/200) with h4|h4
        · rcases le_total (E f) (17/200) with h2|h2
          · rcases le_total (E f) (3/40) with h1|h1
            · exact row_0000 inputs hf hw (by linarith) (by linarith)
            · exact row_0001 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (21/200) with h3|h3
            · exact row_0002 inputs hf hw (by linarith) (by linarith)
            · exact row_0003 inputs hf hw (by linarith) (by linarith)
        · rcases le_total (E f) (9/40) with h6|h6
          · rcases le_total (E f) (7/40) with h5|h5
            · exact row_0004 inputs hf hw (by linarith) (by linarith)
            · exact row_0005 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (11/40) with h7|h7
            · exact row_0006 inputs hf hw (by linarith) (by linarith)
            · exact row_0007 inputs hf hw (by linarith) (by linarith)
      · rcases le_total (E f) (89/200) with h12|h12
        · rcases le_total (E f) (79/200) with h10|h10
          · rcases le_total (E f) (73/200) with h9|h9
            · exact row_0008 inputs hf hw (by linarith) (by linarith)
            · exact row_0009 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (17/40) with h11|h11
            · exact row_0010 inputs hf hw (by linarith) (by linarith)
            · exact row_0011 inputs hf hw (by linarith) (by linarith)
        · rcases le_total (E f) (19/40) with h14|h14
          · rcases le_total (E f) (93/200) with h13|h13
            · exact row_0012 inputs hf hw (by linarith) (by linarith)
            · exact row_0013 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (97/200) with h15|h15
            · exact row_0014 inputs hf hw (by linarith) (by linarith)
            · rcases le_total (E f) (99/200) with h16|h16
              · exact row_0015 inputs hf hw (by linarith) (by linarith)
              · exact row_0016 inputs hf hw (by linarith) (by linarith)
    · rcases le_total (E f) (293/500) with h26|h26
      · rcases le_total (E f) (267/500) with h21|h21
        · rcases le_total (E f) (259/500) with h19|h19
          · rcases le_total (E f) (51/100) with h18|h18
            · exact row_0017 inputs hf hw (by linarith) (by linarith)
            · exact row_0018 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (263/500) with h20|h20
            · exact row_0019 inputs hf hw (by linarith) (by linarith)
            · exact row_0020 inputs hf hw (by linarith) (by linarith)
        · rcases le_total (E f) (277/500) with h23|h23
          · rcases le_total (E f) (68/125) with h22|h22
            · exact row_0021 inputs hf hw (by linarith) (by linarith)
            · exact row_0022 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (141/250) with h24|h24
            · exact row_0023 inputs hf hw (by linarith) (by linarith)
            · rcases le_total (E f) (287/500) with h25|h25
              · exact row_0024 inputs hf hw (by linarith) (by linarith)
              · exact row_0025 inputs hf hw (by linarith) (by linarith)
      · rcases le_total (E f) (313/500) with h30|h30
        · rcases le_total (E f) (303/500) with h28|h28
          · rcases le_total (E f) (149/250) with h27|h27
            · exact row_0026 inputs hf hw (by linarith) (by linarith)
            · exact row_0027 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (77/125) with h29|h29
            · exact row_0028 inputs hf hw (by linarith) (by linarith)
            · exact row_0029 inputs hf hw (by linarith) (by linarith)
        · rcases le_total (E f) (323/500) with h32|h32
          · rcases le_total (E f) (159/250) with h31|h31
            · exact row_0030 inputs hf hw (by linarith) (by linarith)
            · exact row_0031 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (82/125) with h33|h33
            · exact row_0032 inputs hf hw (by linarith) (by linarith)
            · rcases le_total (E f) (167/250) with h34|h34
              · exact row_0033 inputs hf hw (by linarith) (by linarith)
              · exact row_0034 inputs hf hw (by linarith) (by linarith)
  · rcases le_total (E f) (413/500) with h53|h53
    · rcases le_total (E f) (383/500) with h44|h44
      · rcases le_total (E f) (181/250) with h39|h39
        · rcases le_total (E f) (88/125) with h37|h37
          · rcases le_total (E f) (173/250) with h36|h36
            · exact row_0035 inputs hf hw (by linarith) (by linarith)
            · exact row_0036 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (357/500) with h38|h38
            · exact row_0037 inputs hf hw (by linarith) (by linarith)
            · exact row_0038 inputs hf hw (by linarith) (by linarith)
        · rcases le_total (E f) (371/500) with h41|h41
          · rcases le_total (E f) (367/500) with h40|h40
            · exact row_0039 inputs hf hw (by linarith) (by linarith)
            · exact row_0040 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (3/4) with h42|h42
            · exact row_0041 inputs hf hw (by linarith) (by linarith)
            · rcases le_total (E f) (379/500) with h43|h43
              · exact row_0042 inputs hf hw (by linarith) (by linarith)
              · exact row_0043 inputs hf hw (by linarith) (by linarith)
      · rcases le_total (E f) (79/100) with h48|h48
        · rcases le_total (E f) (389/500) with h46|h46
          · rcases le_total (E f) (193/250) with h45|h45
            · exact row_0044 inputs hf hw (by linarith) (by linarith)
            · exact row_0045 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (98/125) with h47|h47
            · exact row_0046 inputs hf hw (by linarith) (by linarith)
            · exact row_0047 inputs hf hw (by linarith) (by linarith)
        · rcases le_total (E f) (401/500) with h50|h50
          · rcases le_total (E f) (199/250) with h49|h49
            · exact row_0048 inputs hf hw (by linarith) (by linarith)
            · exact row_0049 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (81/100) with h51|h51
            · exact row_0050 inputs hf hw (by linarith) (by linarith)
            · rcases le_total (E f) (409/500) with h52|h52
              · exact row_0051 inputs hf hw (by linarith) (by linarith)
              · exact row_0052 inputs hf hw (by linarith) (by linarith)
    · rcases le_total (E f) (22/25) with h62|h62
      · rcases le_total (E f) (427/500) with h57|h57
        · rcases le_total (E f) (421/500) with h55|h55
          · rcases le_total (E f) (417/500) with h54|h54
            · exact row_0053 inputs hf hw (by linarith) (by linarith)
            · exact row_0054 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (106/125) with h56|h56
            · exact row_0055 inputs hf hw (by linarith) (by linarith)
            · exact row_0056 inputs hf hw (by linarith) (by linarith)
        · rcases le_total (E f) (433/500) with h59|h59
          · rcases le_total (E f) (43/50) with h58|h58
            · exact row_0057 inputs hf hw (by linarith) (by linarith)
            · exact row_0058 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (871/1000) with h60|h60
            · exact row_0059 inputs hf hw (by linarith) (by linarith)
            · rcases le_total (E f) (219/250) with h61|h61
              · exact row_0060 inputs hf hw (by linarith) (by linarith)
              · exact row_0061 inputs hf hw (by linarith) (by linarith)
      · rcases le_total (E f) (223/250) with h66|h66
        · rcases le_total (E f) (443/500) with h64|h64
          · rcases le_total (E f) (883/1000) with h63|h63
            · exact row_0062 inputs hf hw (by linarith) (by linarith)
            · exact row_0063 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (889/1000) with h65|h65
            · exact row_0064 inputs hf hw (by linarith) (by linarith)
            · exact row_0065 inputs hf hw (by linarith) (by linarith)
        · rcases le_total (E f) (112/125) with h68|h68
          · rcases le_total (E f) (447/500) with h67|h67
            · exact row_0066 inputs hf hw (by linarith) (by linarith)
            · exact row_0067 inputs hf hw (by linarith) (by linarith)
          · rcases le_total (E f) (449/500) with h69|h69
            · exact row_0068 inputs hf hw (by linarith) (by linarith)
            · rcases le_total (E f) (899/1000) with h70|h70
              · exact row_0069 inputs hf hw (by linarith) (by linarith)
              · exact row_0070 inputs hf hw (by linarith) (by linarith)

end Conj39RowAssembly
#print axioms Conj39RowAssembly.cover
