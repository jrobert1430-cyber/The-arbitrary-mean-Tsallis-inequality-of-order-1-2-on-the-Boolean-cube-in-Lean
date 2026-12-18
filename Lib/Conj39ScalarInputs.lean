import Lib.Conj39RowAssembly

namespace Conj39ScalarInputs
open QStab Conj39Rows Conj39KyEnergy

structure Chains : Prop where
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
  witness_0018 : ∀ m : ℝ, (51/100) ≤ m → m ≤ (259/500) → Witness m (791931/1000000) (-17783/62500) (172399/50000) (136881/100000)
  witness_0019 : ∀ m : ℝ, (259/500) ≤ m → m ≤ (263/500) → Witness m (159851/200000) (-72393/250000) (3446229/1000000) (1342787/1000000)
  witness_0020 : ∀ m : ℝ, (263/500) ≤ m → m ≤ (267/500) → Witness m (4039/5000) (-294783/1000000) (3448649/1000000) (65897/50000)
  witness_0021 : ∀ m : ℝ, (267/500) ≤ m → m ≤ (68/125) → Witness m (163269/200000) (-301067/1000000) (688909/200000) (2499/2000)
  witness_0022 : ∀ m : ℝ, (68/125) ≤ m → m ≤ (277/500) → Witness m (826721/1000000) (-9623/31250) (3444629/1000000) (299363/250000)
  witness_0023 : ∀ m : ℝ, (277/500) ≤ m → m ≤ (141/250) → Witness m (837097/1000000) (-314953/1000000) (3443877/1000000) (1132139/1000000)
  witness_0024 : ∀ m : ℝ, (141/250) ≤ m → m ≤ (287/500) → Witness m (169983/200000) (-322757/1000000) (3450897/1000000) (213691/200000)
  witness_0025 : ∀ m : ℝ, (287/500) ≤ m → m ≤ (293/500) → Witness m (861511/1000000) (-166101/500000) (688193/200000) (985223/1000000)
  witness_0026 : ∀ m : ℝ, (293/500) ≤ m → m ≤ (149/250) → Witness m (17509/20000) (-34083/100000) (3447151/1000000) (36759/40000)
  witness_0027 : ∀ m : ℝ, (149/250) ≤ m → m ≤ (303/500) → Witness m (887901/1000000) (-349979/1000000) (430609/125000) (424643/500000)
  witness_0028 : ∀ m : ℝ, (303/500) ≤ m → m ≤ (77/125) → Witness m (450551/500000) (-89927/250000) (10759/3125) (389269/500000)
  witness_0029 : ∀ m : ℝ, (77/125) ≤ m → m ≤ (313/500) → Witness m (18287/20000) (-369959/1000000) (859527/250000) (17717/25000)
  witness_0030 : ∀ m : ℝ, (313/500) ≤ m → m ≤ (159/250) → Witness m (92799/100000) (-190419/500000) (858107/250000) (632467/1000000)
  witness_0031 : ∀ m : ℝ, (159/250) ≤ m → m ≤ (323/500) → Witness m (471039/500000) (-196243/500000) (3425319/1000000) (139107/250000)
  witness_0032 : ∀ m : ℝ, (323/500) ≤ m → m ≤ (82/125) → Witness m (956059/1000000) (-4049/10000) (3412673/1000000) (10131/20000)
  witness_0033 : ∀ m : ℝ, (82/125) ≤ m → m ≤ (167/250) → Witness m (488111/500000) (-105279/250000) (3407561/1000000) (41719/100000)
  witness_0034 : ∀ m : ℝ, (167/250) ≤ m → m ≤ (17/25) → Witness m (99271/100000) (-438031/1000000) (846203/250000) (323997/1000000)
  witness_0035 : ∀ m : ℝ, (17/25) ≤ m → m ≤ (173/250) → Witness m (1013469/1000000) (-14279/31250) (210727/62500) (230059/1000000)
  witness_0036 : ∀ m : ℝ, (173/250) ≤ m → m ≤ (88/125) → Witness m (129063/125000) (-238571/500000) (836839/250000) (133527/1000000)
  witness_0037 : ∀ m : ℝ, (88/125) ≤ m → m ≤ (357/500) → Witness m (527281/500000) (-61983/125000) (334293/100000) (47027/1000000)
  witness_0038 : ∀ m : ℝ, (357/500) ≤ m → m ≤ (181/250) → Witness m (1071217/1000000) (-25759/50000) (3315009/1000000) (0)
  witness_0039 : ∀ m : ℝ, (181/250) ≤ m → m ≤ (367/500) → Witness m (545063/500000) (-535637/1000000) (657629/200000) (0)
  witness_0040 : ∀ m : ℝ, (367/500) ≤ m → m ≤ (371/500) → Witness m (555107/500000) (-138273/250000) (3278463/1000000) (0)
  witness_0041 : ∀ m : ℝ, (371/500) ≤ m → m ≤ (3/4) → Witness m (563073/500000) (-57107/100000) (3253771/1000000) (0)
  witness_0042 : ∀ m : ℝ, (3/4) ≤ m → m ≤ (379/500) → Witness m (1140987/1000000) (-11797/20000) (805687/250000) (0)
  witness_0043 : ∀ m : ℝ, (379/500) ≤ m → m ≤ (383/500) → Witness m (231183/200000) (-121823/200000) (3189417/1000000) (0)
  witness_0044 : ∀ m : ℝ, (383/500) ≤ m → m ≤ (193/250) → Witness m (235201/200000) (-156351/250000) (3186869/1000000) (0)
  witness_0045 : ∀ m : ℝ, (193/250) ≤ m → m ≤ (389/500) → Witness m (1187761/1000000) (-160231/250000) (3159827/1000000) (0)
  witness_0046 : ∀ m : ℝ, (389/500) ≤ m → m ≤ (98/125) → Witness m (1201809/1000000) (-657481/1000000) (3136763/1000000) (0)
  witness_0047 : ∀ m : ℝ, (98/125) ≤ m → m ≤ (79/100) → Witness m (1218729/1000000) (-337671/500000) (31189/10000) (0)
  witness_0048 : ∀ m : ℝ, (79/100) ≤ m → m ≤ (199/250) → Witness m (1237661/1000000) (-694001/1000000) (3103961/1000000) (0)
  witness_0049 : ∀ m : ℝ, (199/250) ≤ m → m ≤ (401/500) → Witness m (1257019/1000000) (-713311/1000000) (3087699/1000000) (0)
  witness_0050 : ∀ m : ℝ, (401/500) ≤ m → m ≤ (81/100) → Witness m (1282043/1000000) (-744651/1000000) (1529919/500000) (0)
  witness_0051 : ∀ m : ℝ, (81/100) ≤ m → m ≤ (409/500) → Witness m (332683/250000) (-196327/250000) (3082321/1000000) (0)
  witness_0052 : ∀ m : ℝ, (409/500) ≤ m → m ≤ (413/500) → Witness m (1374817/1000000) (-829/1000) (771651/250000) (0)
  witness_0053 : ∀ m : ℝ, (413/500) ≤ m → m ≤ (417/500) → Witness m (355281/250000) (-877757/1000000) (3087139/1000000) (0)
  witness_0054 : ∀ m : ℝ, (417/500) ≤ m → m ≤ (421/500) → Witness m (737441/500000) (-929619/1000000) (618951/200000) (0)
  witness_0055 : ∀ m : ℝ, (421/500) ≤ m → m ≤ (106/125) → Witness m (1523961/1000000) (-484863/500000) (38903/12500) (0)
  witness_0056 : ∀ m : ℝ, (106/125) ≤ m → m ≤ (427/500) → Witness m (195787/125000) (-203371/200000) (3109983/1000000) (0)
  witness_0057 : ∀ m : ℝ, (427/500) ≤ m → m ≤ (43/50) → Witness m (1611877/1000000) (-266687/250000) (621653/200000) (0)
  witness_0058 : ∀ m : ℝ, (43/50) ≤ m → m ≤ (433/500) → Witness m (1661959/1000000) (-224801/200000) (3107421/1000000) (0)
  witness_0059 : ∀ m : ℝ, (433/500) ≤ m → m ≤ (871/1000) → Witness m (68377/40000) (-1170881/1000000) (3111749/1000000) (0)
  witness_0060 : ∀ m : ℝ, (871/1000) ≤ m → m ≤ (219/250) → Witness m (1754359/1000000) (-245121/200000) (3106079/1000000) (0)
  witness_0061 : ∀ m : ℝ, (219/250) ≤ m → m ≤ (22/25) → Witness m (1803861/1000000) (-636159/500000) (3121121/1000000) (0)
  witness_0062 : ∀ m : ℝ, (22/25) ≤ m → m ≤ (883/1000) → Witness m (1842151/1000000) (-261247/200000) (1565501/500000) (0)
  witness_0063 : ∀ m : ℝ, (883/1000) ≤ m → m ≤ (443/500) → Witness m (234521/125000) (-1346713/1000000) (3131001/1000000) (0)
  witness_0064 : ∀ m : ℝ, (443/500) ≤ m → m ≤ (889/1000) → Witness m (1906207/1000000) (-692779/500000) (3122003/1000000) (0)
  witness_0065 : ∀ m : ℝ, (889/1000) ≤ m → m ≤ (223/250) → Witness m (972477/500000) (-1432303/1000000) (3124721/1000000) (0)
  witness_0066 : ∀ m : ℝ, (223/250) ≤ m → m ≤ (447/500) → Witness m (1979569/1000000) (-91139/62500) (1569439/500000) (0)
  witness_0067 : ∀ m : ℝ, (447/500) ≤ m → m ≤ (112/125) → Witness m (2005797/1000000) (-745463/500000) (3138259/1000000) (0)
  witness_0068 : ∀ m : ℝ, (112/125) ≤ m → m ≤ (449/500) → Witness m (2031607/1000000) (-1520949/1000000) (783921/250000) (0)
  witness_0069 : ∀ m : ℝ, (449/500) ≤ m → m ≤ (899/1000) → Witness m (2055663/1000000) (-382101/250000) (3150999/1000000) (0)
  witness_0070 : ∀ m : ℝ, (899/1000) ≤ m → m ≤ (9/10) → Witness m (2069917/1000000) (-1544401/1000000) (126033/40000) (0)

structure Margins (U : ℝ → ℝ) : Prop where
  margin_0017 : ∀ m : ℝ, (1/2) ≤ m → m ≤ (51/100) → Margin U m (301/100000)
  margin_0018 : ∀ m : ℝ, (51/100) ≤ m → m ≤ (259/500) → Margin U m (33/10000)
  margin_0019 : ∀ m : ℝ, (259/500) ≤ m → m ≤ (263/500) → Margin U m (89/25000)
  margin_0020 : ∀ m : ℝ, (263/500) ≤ m → m ≤ (267/500) → Margin U m (383/100000)
  margin_0021 : ∀ m : ℝ, (267/500) ≤ m → m ≤ (68/125) → Margin U m (413/100000)
  margin_0022 : ∀ m : ℝ, (68/125) ≤ m → m ≤ (277/500) → Margin U m (227/50000)
  margin_0023 : ∀ m : ℝ, (277/500) ≤ m → m ≤ (141/250) → Margin U m (1/200)
  margin_0024 : ∀ m : ℝ, (141/250) ≤ m → m ≤ (287/500) → Margin U m (11/2000)
  margin_0025 : ∀ m : ℝ, (287/500) ≤ m → m ≤ (293/500) → Margin U m (303/50000)
  margin_0026 : ∀ m : ℝ, (293/500) ≤ m → m ≤ (149/250) → Margin U m (681/100000)
  margin_0027 : ∀ m : ℝ, (149/250) ≤ m → m ≤ (303/500) → Margin U m (751/100000)
  margin_0028 : ∀ m : ℝ, (303/500) ≤ m → m ≤ (77/125) → Margin U m (207/25000)
  margin_0029 : ∀ m : ℝ, (77/125) ≤ m → m ≤ (313/500) → Margin U m (457/50000)
  margin_0030 : ∀ m : ℝ, (313/500) ≤ m → m ≤ (159/250) → Margin U m (1009/100000)
  margin_0031 : ∀ m : ℝ, (159/250) ≤ m → m ≤ (323/500) → Margin U m (557/50000)
  margin_0032 : ∀ m : ℝ, (323/500) ≤ m → m ≤ (82/125) → Margin U m (123/10000)
  margin_0033 : ∀ m : ℝ, (82/125) ≤ m → m ≤ (167/250) → Margin U m (679/50000)
  margin_0034 : ∀ m : ℝ, (167/250) ≤ m → m ≤ (17/25) → Margin U m (153/10000)
  margin_0035 : ∀ m : ℝ, (17/25) ≤ m → m ≤ (173/250) → Margin U m (431/25000)
  margin_0036 : ∀ m : ℝ, (173/250) ≤ m → m ≤ (88/125) → Margin U m (971/50000)
  margin_0037 : ∀ m : ℝ, (88/125) ≤ m → m ≤ (357/500) → Margin U m (547/25000)
  margin_0038 : ∀ m : ℝ, (357/500) ≤ m → m ≤ (181/250) → Margin U m (2417/100000)
  margin_0039 : ∀ m : ℝ, (181/250) ≤ m → m ≤ (367/500) → Margin U m (2669/100000)
  margin_0040 : ∀ m : ℝ, (367/500) ≤ m → m ≤ (371/500) → Margin U m (737/25000)
  margin_0041 : ∀ m : ℝ, (371/500) ≤ m → m ≤ (3/4) → Margin U m (3191/100000)
  margin_0042 : ∀ m : ℝ, (3/4) ≤ m → m ≤ (379/500) → Margin U m (1727/50000)
  margin_0043 : ∀ m : ℝ, (379/500) ≤ m → m ≤ (383/500) → Margin U m (3739/100000)
  margin_0044 : ∀ m : ℝ, (383/500) ≤ m → m ≤ (193/250) → Margin U m (4047/100000)
  margin_0045 : ∀ m : ℝ, (193/250) ≤ m → m ≤ (389/500) → Margin U m (859/20000)
  margin_0046 : ∀ m : ℝ, (389/500) ≤ m → m ≤ (98/125) → Margin U m (2279/50000)
  margin_0047 : ∀ m : ℝ, (98/125) ≤ m → m ≤ (79/100) → Margin U m (2419/50000)
  margin_0048 : ∀ m : ℝ, (79/100) ≤ m → m ≤ (199/250) → Margin U m (2567/50000)
  margin_0049 : ∀ m : ℝ, (199/250) ≤ m → m ≤ (401/500) → Margin U m (5449/100000)
  margin_0050 : ∀ m : ℝ, (401/500) ≤ m → m ≤ (81/100) → Margin U m (5783/100000)
  margin_0051 : ∀ m : ℝ, (81/100) ≤ m → m ≤ (409/500) → Margin U m (6261/100000)
  margin_0052 : ∀ m : ℝ, (409/500) ≤ m → m ≤ (413/500) → Margin U m (339/5000)
  margin_0053 : ∀ m : ℝ, (413/500) ≤ m → m ≤ (417/500) → Margin U m (7343/100000)
  margin_0054 : ∀ m : ℝ, (417/500) ≤ m → m ≤ (421/500) → Margin U m (1591/20000)
  margin_0055 : ∀ m : ℝ, (421/500) ≤ m → m ≤ (106/125) → Margin U m (431/5000)
  margin_0056 : ∀ m : ℝ, (106/125) ≤ m → m ≤ (427/500) → Margin U m (9157/100000)
  margin_0057 : ∀ m : ℝ, (427/500) ≤ m → m ≤ (43/50) → Margin U m (9729/100000)
  margin_0058 : ∀ m : ℝ, (43/50) ≤ m → m ≤ (433/500) → Margin U m (517/5000)
  margin_0059 : ∀ m : ℝ, (433/500) ≤ m → m ≤ (871/1000) → Margin U m (10993/100000)
  margin_0060 : ∀ m : ℝ, (871/1000) ≤ m → m ≤ (219/250) → Margin U m (11571/100000)
  margin_0061 : ∀ m : ℝ, (219/250) ≤ m → m ≤ (22/25) → Margin U m (12183/100000)
  margin_0062 : ∀ m : ℝ, (22/25) ≤ m → m ≤ (883/1000) → Margin U m (12699/100000)
  margin_0063 : ∀ m : ℝ, (883/1000) ≤ m → m ≤ (443/500) → Margin U m (6551/50000)
  margin_0064 : ∀ m : ℝ, (443/500) ≤ m → m ≤ (889/1000) → Margin U m (13519/100000)
  margin_0065 : ∀ m : ℝ, (889/1000) ≤ m → m ≤ (223/250) → Margin U m (13951/100000)
  margin_0066 : ∀ m : ℝ, (223/250) ≤ m → m ≤ (447/500) → Margin U m (14399/100000)
  margin_0067 : ∀ m : ℝ, (447/500) ≤ m → m ≤ (112/125) → Margin U m (3677/25000)
  margin_0068 : ∀ m : ℝ, (112/125) ≤ m → m ≤ (449/500) → Margin U m (15023/100000)
  margin_0069 : ∀ m : ℝ, (449/500) ≤ m → m ≤ (899/1000) → Margin U m (15347/100000)
  margin_0070 : ∀ m : ℝ, (899/1000) ≤ m → m ≤ (9/10) → Margin U m (1939/12500)

structure Weights : Prop where
  weight_0018 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (51/100) ≤ E f → E f ≤ (259/500) → W1 f ≤ (489338023729/1000000000000)
  weight_0019 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (259/500) ≤ E f → E f ≤ (263/500) → W1 f ≤ (299276540751321/625000000000000)
  weight_0020 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (263/500) ≤ E f → E f ≤ (267/500) → W1 f ≤ (2919085012089/6250000000000)
  weight_0021 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (267/500) ≤ E f → E f ≤ (68/125) → W1 f ≤ (284297468821129/625000000000000)
  weight_0022 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (68/125) ≤ E f → E f ≤ (277/500) → W1 f ≤ (68937467573881/156250000000000)
  weight_0023 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (277/500) ≤ E f → E f ≤ (141/250) → W1 f ≤ (267332735197969/625000000000000)
  weight_0024 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (141/250) ≤ E f → E f ≤ (287/500) → W1 f ≤ (645601001049/1562500000000)
  weight_0025 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (287/500) ≤ E f → E f ≤ (293/500) → W1 f ≤ (996579473410609/2500000000000000)
  weight_0026 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (293/500) ≤ E f → E f ≤ (149/250) → W1 f ≤ (9595144345609/25000000000000)
  weight_0027 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (149/250) ≤ E f → E f ≤ (303/500) → W1 f ≤ (231701277297169/625000000000000)
  weight_0028 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (303/500) ≤ E f → E f ≤ (77/125) → W1 f ≤ (893758199932521/2500000000000000)
  weight_0029 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (77/125) ≤ E f → E f ≤ (313/500) → W1 f ≤ (13457987631169/39062500000000)
  weight_0030 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (313/500) ≤ E f → E f ≤ (159/250) → W1 f ≤ (829464134575561/2500000000000000)
  weight_0031 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (159/250) ≤ E f → E f ≤ (323/500) → W1 f ≤ (199554244618689/625000000000000)
  weight_0032 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (323/500) ≤ E f → E f ≤ (82/125) → W1 f ≤ (767569740092401/2500000000000000)
  weight_0033 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (82/125) ≤ E f → E f ≤ (167/250) → W1 f ≤ (45475507063809/156250000000000)
  weight_0034 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (167/250) ≤ E f → E f ≤ (17/25) → W1 f ≤ (2711690051841/9765625000000)
  weight_0035 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (17/25) ≤ E f → E f ≤ (173/250) → W1 f ≤ (102759354721/390625000000)
  weight_0036 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (173/250) ≤ E f → E f ≤ (88/125) → W1 f ≤ (156162787173121/625000000000000)
  weight_0037 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (88/125) ≤ E f → E f ≤ (357/500) → W1 f ≤ (37030766554681/156250000000000)
  weight_0038 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (357/500) ≤ E f → E f ≤ (181/250) → W1 f ≤ (566342376606601/2500000000000000)
  weight_0039 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (181/250) ≤ E f → E f ≤ (367/500) → W1 f ≤ (134730365090281/625000000000000)
  weight_0040 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (367/500) ≤ E f → E f ≤ (371/500) → W1 f ≤ (8029611993649/39062500000000)
  weight_0041 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (371/500) ≤ E f → E f ≤ (3/4) → W1 f ≤ (493078501247641/2500000000000000)
  weight_0042 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (3/4) ≤ E f → E f ≤ (379/500) → W1 f ≤ (18948609/100000000)
  weight_0043 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (379/500) ≤ E f → E f ≤ (383/500) → W1 f ≤ (7097476763881/39062500000000)
  weight_0044 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (383/500) ≤ E f → E f ≤ (193/250) → W1 f ≤ (6799541253649/39062500000000)
  weight_0045 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (193/250) ≤ E f → E f ≤ (389/500) → W1 f ≤ (1645070455609/9765625000000)
  weight_0046 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (389/500) ≤ E f → E f ≤ (98/125) → W1 f ≤ (405921071235289/2500000000000000)
  weight_0047 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (98/125) ≤ E f → E f ≤ (79/100) → W1 f ≤ (974044641969/6250000000000)
  weight_0048 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (79/100) ≤ E f → E f ≤ (199/250) → W1 f ≤ (596000984121/4000000000000)
  weight_0049 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (199/250) ≤ E f → E f ≤ (401/500) → W1 f ≤ (3557678764761/25000000000000)
  weight_0050 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (401/500) ≤ E f → E f ≤ (81/100) → W1 f ≤ (338517791715609/2500000000000000)
  weight_0051 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (81/100) ≤ E f → E f ≤ (409/500) → W1 f ≤ (12302580889/97656250000)
  weight_0052 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (409/500) ≤ E f → E f ≤ (413/500) → W1 f ≤ (1154337508801/9765625000000)
  weight_0053 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (413/500) ≤ E f → E f ≤ (417/500) → W1 f ≤ (16888042116/152587890625)
  weight_0054 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (417/500) ≤ E f → E f ≤ (421/500) → W1 f ≤ (255059457477561/2500000000000000)
  weight_0055 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (421/500) ≤ E f → E f ≤ (106/125) → W1 f ≤ (236807563433809/2500000000000000)
  weight_0056 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (106/125) ≤ E f → E f ≤ (427/500) → W1 f ≤ (218323497001/2441406250000)
  weight_0057 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (427/500) ≤ E f → E f ≤ (43/50) → W1 f ≤ (209851931595289/2500000000000000)
  weight_0058 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (43/50) ≤ E f → E f ≤ (433/500) → W1 f ≤ (1967996539609/25000000000000)
  weight_0059 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (433/500) ≤ E f → E f ≤ (871/1000) → W1 f ≤ (184166422648849/2500000000000000)
  weight_0060 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (871/1000) ≤ E f → E f ≤ (219/250) → W1 f ≤ (695835338873481/10000000000000000)
  weight_0061 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (219/250) ≤ E f → E f ≤ (22/25) → W1 f ≤ (41010562794601/625000000000000)
  weight_0062 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (22/25) ≤ E f → E f ≤ (883/1000) → W1 f ≤ (390538754761/6250000000000)
  weight_0063 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (883/1000) ≤ E f → E f ≤ (443/500) → W1 f ≤ (601024890924481/10000000000000000)
  weight_0064 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (443/500) ≤ E f → E f ≤ (889/1000) → W1 f ≤ (144412831461721/2500000000000000)
  weight_0065 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (889/1000) ≤ E f → E f ≤ (223/250) → W1 f ≤ (554741312384809/10000000000000000)
  weight_0066 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (223/250) ≤ E f → E f ≤ (447/500) → W1 f ≤ (33268428158641/625000000000000)
  weight_0067 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (447/500) ≤ E f → E f ≤ (112/125) → W1 f ≤ (129397017828961/2500000000000000)
  weight_0068 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (112/125) ≤ E f → E f ≤ (449/500) → W1 f ≤ (78312104649/1562500000000)
  weight_0069 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (449/500) ≤ E f → E f ≤ (899/1000) → W1 f ≤ (4849891849009/100000000000000)
  weight_0070 : ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ}, IsBoolean f →
    (899/1000) ≤ E f → E f ≤ (9/10) → W1 f ≤ (19079397792009/400000000000000)

theorem assemble {U : ℝ → ℝ} (witness : Chains) (margin : Margins U) (weight : Weights) :
    Conj39RowAssembly.Inputs U where
  witness_0000 := witness.witness_0000
  witness_0001 := witness.witness_0001
  witness_0002 := witness.witness_0002
  witness_0003 := witness.witness_0003
  witness_0004 := witness.witness_0004
  witness_0005 := witness.witness_0005
  witness_0006 := witness.witness_0006
  witness_0007 := witness.witness_0007
  witness_0008 := witness.witness_0008
  witness_0009 := witness.witness_0009
  witness_0010 := witness.witness_0010
  witness_0011 := witness.witness_0011
  witness_0012 := witness.witness_0012
  witness_0013 := witness.witness_0013
  witness_0014 := witness.witness_0014
  witness_0015 := witness.witness_0015
  witness_0016 := witness.witness_0016
  witness_0017 := witness.witness_0017
  margin_0017 := margin.margin_0017
  witness_0018 := witness.witness_0018
  margin_0018 := margin.margin_0018
  weight_0018 := weight.weight_0018
  witness_0019 := witness.witness_0019
  margin_0019 := margin.margin_0019
  weight_0019 := weight.weight_0019
  witness_0020 := witness.witness_0020
  margin_0020 := margin.margin_0020
  weight_0020 := weight.weight_0020
  witness_0021 := witness.witness_0021
  margin_0021 := margin.margin_0021
  weight_0021 := weight.weight_0021
  witness_0022 := witness.witness_0022
  margin_0022 := margin.margin_0022
  weight_0022 := weight.weight_0022
  witness_0023 := witness.witness_0023
  margin_0023 := margin.margin_0023
  weight_0023 := weight.weight_0023
  witness_0024 := witness.witness_0024
  margin_0024 := margin.margin_0024
  weight_0024 := weight.weight_0024
  witness_0025 := witness.witness_0025
  margin_0025 := margin.margin_0025
  weight_0025 := weight.weight_0025
  witness_0026 := witness.witness_0026
  margin_0026 := margin.margin_0026
  weight_0026 := weight.weight_0026
  witness_0027 := witness.witness_0027
  margin_0027 := margin.margin_0027
  weight_0027 := weight.weight_0027
  witness_0028 := witness.witness_0028
  margin_0028 := margin.margin_0028
  weight_0028 := weight.weight_0028
  witness_0029 := witness.witness_0029
  margin_0029 := margin.margin_0029
  weight_0029 := weight.weight_0029
  witness_0030 := witness.witness_0030
  margin_0030 := margin.margin_0030
  weight_0030 := weight.weight_0030
  witness_0031 := witness.witness_0031
  margin_0031 := margin.margin_0031
  weight_0031 := weight.weight_0031
  witness_0032 := witness.witness_0032
  margin_0032 := margin.margin_0032
  weight_0032 := weight.weight_0032
  witness_0033 := witness.witness_0033
  margin_0033 := margin.margin_0033
  weight_0033 := weight.weight_0033
  witness_0034 := witness.witness_0034
  margin_0034 := margin.margin_0034
  weight_0034 := weight.weight_0034
  witness_0035 := witness.witness_0035
  margin_0035 := margin.margin_0035
  weight_0035 := weight.weight_0035
  witness_0036 := witness.witness_0036
  margin_0036 := margin.margin_0036
  weight_0036 := weight.weight_0036
  witness_0037 := witness.witness_0037
  margin_0037 := margin.margin_0037
  weight_0037 := weight.weight_0037
  witness_0038 := witness.witness_0038
  margin_0038 := margin.margin_0038
  weight_0038 := weight.weight_0038
  witness_0039 := witness.witness_0039
  margin_0039 := margin.margin_0039
  weight_0039 := weight.weight_0039
  witness_0040 := witness.witness_0040
  margin_0040 := margin.margin_0040
  weight_0040 := weight.weight_0040
  witness_0041 := witness.witness_0041
  margin_0041 := margin.margin_0041
  weight_0041 := weight.weight_0041
  witness_0042 := witness.witness_0042
  margin_0042 := margin.margin_0042
  weight_0042 := weight.weight_0042
  witness_0043 := witness.witness_0043
  margin_0043 := margin.margin_0043
  weight_0043 := weight.weight_0043
  witness_0044 := witness.witness_0044
  margin_0044 := margin.margin_0044
  weight_0044 := weight.weight_0044
  witness_0045 := witness.witness_0045
  margin_0045 := margin.margin_0045
  weight_0045 := weight.weight_0045
  witness_0046 := witness.witness_0046
  margin_0046 := margin.margin_0046
  weight_0046 := weight.weight_0046
  witness_0047 := witness.witness_0047
  margin_0047 := margin.margin_0047
  weight_0047 := weight.weight_0047
  witness_0048 := witness.witness_0048
  margin_0048 := margin.margin_0048
  weight_0048 := weight.weight_0048
  witness_0049 := witness.witness_0049
  margin_0049 := margin.margin_0049
  weight_0049 := weight.weight_0049
  witness_0050 := witness.witness_0050
  margin_0050 := margin.margin_0050
  weight_0050 := weight.weight_0050
  witness_0051 := witness.witness_0051
  margin_0051 := margin.margin_0051
  weight_0051 := weight.weight_0051
  witness_0052 := witness.witness_0052
  margin_0052 := margin.margin_0052
  weight_0052 := weight.weight_0052
  witness_0053 := witness.witness_0053
  margin_0053 := margin.margin_0053
  weight_0053 := weight.weight_0053
  witness_0054 := witness.witness_0054
  margin_0054 := margin.margin_0054
  weight_0054 := weight.weight_0054
  witness_0055 := witness.witness_0055
  margin_0055 := margin.margin_0055
  weight_0055 := weight.weight_0055
  witness_0056 := witness.witness_0056
  margin_0056 := margin.margin_0056
  weight_0056 := weight.weight_0056
  witness_0057 := witness.witness_0057
  margin_0057 := margin.margin_0057
  weight_0057 := weight.weight_0057
  witness_0058 := witness.witness_0058
  margin_0058 := margin.margin_0058
  weight_0058 := weight.weight_0058
  witness_0059 := witness.witness_0059
  margin_0059 := margin.margin_0059
  weight_0059 := weight.weight_0059
  witness_0060 := witness.witness_0060
  margin_0060 := margin.margin_0060
  weight_0060 := weight.weight_0060
  witness_0061 := witness.witness_0061
  margin_0061 := margin.margin_0061
  weight_0061 := weight.weight_0061
  witness_0062 := witness.witness_0062
  margin_0062 := margin.margin_0062
  weight_0062 := weight.weight_0062
  witness_0063 := witness.witness_0063
  margin_0063 := margin.margin_0063
  weight_0063 := weight.weight_0063
  witness_0064 := witness.witness_0064
  margin_0064 := margin.margin_0064
  weight_0064 := weight.weight_0064
  witness_0065 := witness.witness_0065
  margin_0065 := margin.margin_0065
  weight_0065 := weight.weight_0065
  witness_0066 := witness.witness_0066
  margin_0066 := margin.margin_0066
  weight_0066 := weight.weight_0066
  witness_0067 := witness.witness_0067
  margin_0067 := margin.margin_0067
  weight_0067 := weight.weight_0067
  witness_0068 := witness.witness_0068
  margin_0068 := margin.margin_0068
  weight_0068 := weight.weight_0068
  witness_0069 := witness.witness_0069
  margin_0069 := margin.margin_0069
  weight_0069 := weight.weight_0069
  witness_0070 := witness.witness_0070
  margin_0070 := margin.margin_0070
  weight_0070 := weight.weight_0070

end Conj39ScalarInputs
#print axioms Conj39ScalarInputs.assemble
