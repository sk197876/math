(** Federer (1969), 5.2.13, p. 551: the construction of F from a
    solution operator. Suppose that to each strongly elliptic
    Y in S^2 Hom(R^m, R^(n-m)) with ellipticity bound c and
    ||Y|| <= M, and to each Omega : R^m -> Hom(R^m, R^(n-m)) with
    compact support and h_delta(Omega) < oo, corresponds a map
    F : R^m -> R^(n-m) of class 1 with
      h_delta(DF) <= gamma_0 h_delta(Omega),   c |DF| <= |Omega|,
      int <DF(x) . D theta(x), Y> dL^m x = (Omega, D theta)
    for all theta in D(R^m, R^(n-m)); in the book F = Omega * DE by
    5.2.11 and 5.2.8(5). Then gamma = 9 gamma_0 has the property of
    5.2.13. Following the proof on p. 551, we choose u in B(b, rho)
    with |omega|_{b,rho} <= 2 |eta|_{b,rho}, where
    omega(x) = eta(x) - eta(u) for x in B(b, rho), extend omega to
    Omega by 5.2.12, apply the solution operator to Omega, and use
    that Omega - eta is constant on U(b, rho). The point u is chosen
    where |eta| attains its minimum on B(b, rho); then
    |eta(u)| (alpha(m) rho^m)^(1/2) <= |eta|_{b,rho}, which replaces
    Federer's averaging over u. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric
  InnerNormInequalities GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts HomSpaceNormTopology
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormClassZeroArithmetic CoveringFamilyUP
  MetricClosedBalls CurrentMapDifferential SymmetricForms
  SymmetricOperatorNorm MeasureUP MeasureRestriction MeasurableFunctionUP
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  SummableRealArithmetic PartialFunctionUP PartialFunctionBasic
  EuclideanLebesgueDimensions EuclideanBallVolume RealPower HolderPowerCutoff
  HolderConstant EllipticL2 EllipticSystemForms EllipticPairingGraphs
  EllipticTestExtension EllipticTestGradient EllipticInwardBalls
  FrozenSystemStatements HolderConstantCalculus BallL2Comparisons
  FrozenTestIntegrals Federer5214Lemmas EuclideanClosedBallCompact
  CompactRelativeMaximum RadialHolderExtensionInner NormOpenDomainLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Federer5213Assembly.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation U := (@metric_open_ball R T).
Local Notation B := (@metric_closed_ball R T).
Local Notation alpha := (euclidean_unit_ball_volume R m).

(** Source for [elliptic_solution_operator_property]: the
    properties of F = Omega * DE asserted in Federer 5.2.11, p. 549,
    and derived in the proof of 5.2.13, p. 551, from 5.2.8(5), for
    the forms Y with ellipticity bound c and ||Y|| <= M and the maps
    Omega with compact support and h_delta(Omega) < oo:
    F is of class 1, h_delta(DF) <= gamma_0 h_delta(Omega),
    c |DF| <= |Omega| and
    int <DF(x) . D theta(x), Y> dL^m x = (Omega, D theta)
    for theta in D(R^m, R^(n-m)). *)
Definition elliptic_solution_operator_property (c M delta gamma0 : R) :=
  forall (Up : S_m H R^o 2) (Om : X -> H),
    is_strong_ellipticity_bound Up c ->
    (symmetric_operator_norm GH.1 NS Up <= M%:E)%E ->
    (holder_constant setT (Om : T -> TH) delta < +oo)%E ->
    (exists r : R, forall x, r < NX x -> Om x = 0) ->
    exists F : X -> Y,
      norm_class GX GY setT F 1%N /\
      (holder_constant setT (D setT F : T -> TH) delta <=
        gamma0%:E * holder_constant setT (Om : T -> TH) delta)%E /\
      (c%:E * elliptic_l2_norm mu (Ht (D setT F)) <=
        elliptic_l2_norm mu (Ht Om))%E /\
      forall theta : X -> Y,
        is_elliptic_system_test setT theta ->
        exists a : R,
          is_elliptic_energy setT (fun _ => Up) (D setT F) (D setT theta) a /\
          elliptic_l2_pairing mu Q (Ht Om) (Ht (D setT theta)) a%:E.

Section Construction.
Variables (c M delta gamma0 : R).
Hypotheses (hm0 : (0 < m)%N) (hd0 : 0 < delta) (hd1 : delta <= 1)
  (hg0 : 0 <= gamma0).
Hypothesis hSol : elliptic_solution_operator_property c M delta gamma0.
Variables (Up : S_m H R^o 2) (b : T) (rho : R) (eta : X -> H).
Hypotheses (hEll : is_strong_ellipticity_bound Up c)
  (hUp : (symmetric_operator_norm GH.1 NS Up <= M%:E)%E)
  (hrho : 0 < rho)
  (heta : (holder_constant (B b rho) (eta : T -> TH) delta < +oo)%E).

Let hc : 0 < c.
Proof. exact: hEll.1. Qed.

Let hInt : forall x, U b rho x -> norm_domain_interior NX (U b rho) x.
Proof. exact: elliptic_euclidean_ball_interior. Qed.

Let hEtaBound : is_holder_bound (B b rho) (eta : T -> TH) delta
  (fine (holder_constant (B b rho) (eta : T -> TH) delta)).
Proof. exact: (holder_constant_finite_value heta).1. Qed.

Let he := fine (holder_constant (B b rho) (eta : T -> TH) delta).

Let he0 : 0 <= he.
Proof. exact: hEtaBound.1. Qed.

(** The map x |-> -|eta(x)| is continuous on B(b, rho). *)
Let hNegCont : {within (B b rho : set T),
  continuous (fun x : T => (- NH (eta x) : R^o))}.
Proof.
apply/subspace_continuousP=> x hx W hW.
have [e he0' hball] := (nbhs_ballP _ W).1 hW.
have hC : 0 < he + 1 by rewrite ltr_wpDl.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have [d [hd hR]] := holder_positive_power_cutoff hC hd0 he2.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
exists d; first exact: hd.
move=> y hxy hy; apply: hball.
rewrite /ball /= -opprD normrN.
have hT := inner_norm_triangle hH (eta y - eta x) (eta x).
rewrite subrK in hT.
have hT' := inner_norm_triangle hH (eta x - eta y) (eta y).
rewrite subrK in hT'.
have hB : NH (eta x - eta y) <= he * real_power (mdist x y) delta :=
  hEtaBound.2 x y hx hy.
have hxy0 : 0 <= mdist x y := mdist_ge0 x y.
have hP := hR (mdist x y) hxy0 (ltW hxy).
have hP0 := real_power_nonnegative (mdist x y) delta.
have hyx : NH (eta y - eta x) = NH (eta x - eta y).
  by rewrite -opprB inner_normN.
have hlt : he * real_power (mdist x y) delta < e.
  have h1 : he * real_power (mdist x y) delta <=
    (he + 1) * real_power (mdist x y) delta.
    by apply: ler_wpM2r=> //; rewrite lerDl.
  apply: le_lt_trans h1 _; apply: le_lt_trans hP _.
  by rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
change (`|NH (eta x) - NH (eta y)| < e).
rewrite ltr_norml; apply/andP; split; lra.
Qed.

Let hMin : exists u, B b rho u /\
  forall x, B b rho x -> NH (eta u) <= NH (eta x).
Proof.
have hne : (B b rho : set T) !=set0.
  by exists b; rewrite /metric_closed_ball /= mdistxx ltW.
have [u [hu hmax]] := continuous_compact_relative_maximum hne
  (@euclidean_closed_metric_ball_compact R m b rho) hNegCont.
exists u; split=> // x hx.
by have := hmax x hx; rewrite lerN2.
Qed.

Let u := xget b [set z | B b rho z /\
  forall x, B b rho x -> NH (eta z) <= NH (eta x)].

Let huP : B b rho u /\ forall x, B b rho x -> NH (eta u) <= NH (eta x).
Proof.
rewrite /u; case: xgetP=> // hn; exfalso.
by have [z hz] := hMin; exact: hn z hz.
Qed.

Let omega := fun x => eta x - eta u.

Let hOmegaC : holder_constant (B b rho) (omega : T -> TH) delta =
  holder_constant (B b rho) (eta : T -> TH) delta.
Proof. exact: holder_constant_shift. Qed.

Let hExt := @federer_5_2_12_hom R m k hm0 b rho delta (omega : X -> TH)
  hrho (introT andP (conj hd0 hd1))
  (ex_intro _ u (conj huP.1 (subrr (eta u))))
  (eq_ind_r (fun z => (z < +oo)%E) heta hOmegaC).

Let Om := xget (fun _ => 0) [set Omega : X -> H |
  (forall x, B b rho x -> Omega x = omega x) /\
  closure [set x : T | (Omega x : TH) <> 0] `<=` B b (3 * rho / 2) /\
  (holder_constant setT (Omega : T -> TH) delta <=
    9%:E * holder_constant (B b rho) (omega : T -> TH) delta)%E /\
  (elliptic_l2_norm mu (Ht Omega) <=
    (2 ^+ m)%:E * elliptic_ball_l2_norm b rho (Ht omega))%E].

Let hOm : (forall x, B b rho x -> Om x = omega x) /\
  closure [set x : T | (Om x : TH) <> 0] `<=` B b (3 * rho / 2) /\
  (holder_constant setT (Om : T -> TH) delta <=
    9%:E * holder_constant (B b rho) (omega : T -> TH) delta)%E /\
  (elliptic_l2_norm mu (Ht Om) <=
    (2 ^+ m)%:E * elliptic_ball_l2_norm b rho (Ht omega))%E.
Proof.
rewrite /Om; case: xgetP=> // hn; exfalso.
by have [z hz] := hExt; exact: hn z hz.
Qed.

Let hOmFin : (holder_constant setT (Om : T -> TH) delta < +oo)%E.
Proof.
apply: le_lt_trans hOm.2.2.1 _.
by rewrite hOmegaC (holder_constant_finite_value heta).2 -EFinM ltry.
Qed.

Let hOmSupp : exists r : R, forall x, r < NX x -> Om x = 0.
Proof.
exists (NX b + 3 * rho / 2)=> x hx.
apply/eqP; rewrite -[_ == _]negbK; apply/negP=> hne.
have hcl : closure [set x : T | (Om x : TH) <> 0] x.
  by apply: subset_closure=> /= h; move: hne; rewrite h eqxx.
have hxB := hOm.2.1 x hcl.
have hd : NX (x - b) <= 3 * rho / 2.
  by have := hxB; rewrite /metric_closed_ball /= inner_metric_distanceE
    -opprB inner_normN.
have hT := inner_norm_triangle hX (x - b) b.
rewrite subrK in hT.
by move: hx hT hd; lra.
Qed.

Let hF := hSol hEll hUp hOmFin hOmSupp.

Let F := xget (fun _ => 0) [set F : X -> Y |
  norm_class GX GY setT F 1%N /\
  (holder_constant setT (D setT F : T -> TH) delta <=
    gamma0%:E * holder_constant setT (Om : T -> TH) delta)%E /\
  (c%:E * elliptic_l2_norm mu (Ht (D setT F)) <=
    elliptic_l2_norm mu (Ht Om))%E /\
  forall theta : X -> Y,
    is_elliptic_system_test setT theta ->
    exists a : R,
      is_elliptic_energy setT (fun _ => Up) (D setT F) (D setT theta) a /\
      elliptic_l2_pairing mu Q (Ht Om) (Ht (D setT theta)) a%:E].

Let hFP : norm_class GX GY setT F 1%N /\
  (holder_constant setT (D setT F : T -> TH) delta <=
    gamma0%:E * holder_constant setT (Om : T -> TH) delta)%E /\
  (c%:E * elliptic_l2_norm mu (Ht (D setT F)) <=
    elliptic_l2_norm mu (Ht Om))%E /\
  forall theta : X -> Y,
    is_elliptic_system_test setT theta ->
    exists a : R,
      is_elliptic_energy setT (fun _ => Up) (D setT F) (D setT theta) a /\
      elliptic_l2_pairing mu Q (Ht Om) (Ht (D setT theta)) a%:E.
Proof.
rewrite /F; case: xgetP=> // hn; exfalso.
by have [z hz] := hF; exact: hn z hz.
Qed.

(** h_delta(DF) <= 9 gamma_0 h_delta(eta), Federer 5.2.13, p. 551. *)
Let hHolder : (holder_constant setT (D setT F : T -> TH) delta <=
  (9 * gamma0)%:E * holder_constant (B b rho) (eta : T -> TH) delta)%E.
Proof.
apply: le_trans hFP.2.1 _.
have h := lee_wpmul2l (x := gamma0%:E) _ hOm.2.2.1.
rewrite lee_fin in h; apply: le_trans (h hg0) _.
by rewrite hOmegaC muleA -EFinM mulrC.
Qed.

(** The bound |eta|_{b,rho} < oo and |omega|_{b,rho} <= 2|eta|_{b,rho}. *)
Let hEtaClass : norm_class_zero NX NH (U b rho) eta.
Proof.
apply: (holder_constant_class_zero (hB := hH) (hC := hX) hInt hd0).
apply: le_lt_trans (holder_constant_subset (eta : T -> TH) delta _) heta.
by move=> x hx; exact: ltW.
Qed.

Let hEtaMeas := elliptic_ball_l2_from_class_zero (fun x hx => hx) hEtaClass.

Let hEtaL2 : exists a, elliptic_ball_l2_norm b rho (Ht eta) = a%:E /\ 0 <= a.
Proof.
have hb : B b rho b by rewrite /metric_closed_ball /= mdistxx ltW.
have hC0 : 0 <= NH (eta b) + he * real_power rho delta.
  apply: addr_ge0; first exact: inner_norm_nonnegative.
  exact: mulr_ge0 he0 (real_power_nonnegative _ _).
have hPt x : U b rho x -> NH (eta x) <= NH (eta b) + he * real_power rho delta.
  move=> hx.
  have hxB : B b rho x := ltW hx.
  have h : NH (eta x - eta b) <= he * real_power (mdist x b) delta :=
    hEtaBound.2 x b hxB hb.
  have hT := inner_norm_triangle hH (eta x - eta b) (eta b).
  rewrite subrK in hT.
  have hP : real_power (mdist x b) delta <= real_power rho delta.
    apply: real_power_monotone (mdist_ge0 _ _) _ hd0.
    by rewrite metric_sym; exact: ltW.
  have hP2 := ler_wpM2l he0 hP.
  by move: hT h hP2; lra.
have h := elliptic_ball_l2_constant_bound hrho hC0 hEtaMeas hPt.
have [a [ha [ha0 _]]] := elliptic_ball_l2_finite hEtaMeas h.
by exists a.
Qed.

Let a := xget 0 [set a | elliptic_ball_l2_norm b rho (Ht eta) = a%:E /\
  0 <= a].

Let haP : elliptic_ball_l2_norm b rho (Ht eta) = a%:E /\ 0 <= a.
Proof.
rewrite /a; case: xgetP=> // hn; exfalso.
by have [z hz] := hEtaL2; exact: hn z hz.
Qed.

Let hOmegaL2 : (elliptic_ball_l2_norm b rho (Ht omega) <= (2 * a)%:E)%E.
Proof.
have hcC : norm_class_zero NX NH (U b rho) (fun _ : X => - eta u).
  exact: (@norm_class_zero_constant R X H NX NH GH (U b rho) (- eta u) hInt).
have hcM := elliptic_ball_l2_from_class_zero (fun x hx => hx) hcC.
have hoC : norm_class_zero NX NH (U b rho) (fun x => eta x + - eta u).
  exact: (@norm_class_zero_add R X H NX NH GH (U b rho) eta _ hEtaClass hcC).
have hoM := elliptic_ball_l2_from_class_zero (fun x hx => hx) hoC.
have hDom : forall x, U b rho x -> NH (- eta u) <= 1 * NH (eta x).
  move=> x hx; rewrite mul1r inner_normN.
  exact: huP.2 x (ltW hx).
have hcD := elliptic_ball_l2_dominated ler01 hcM hEtaMeas haP.1 hDom.
rewrite mul1r in hcD.
have [cv [hcv [_ hcva]]] := elliptic_ball_l2_finite hcM hcD.
have [n [ub hub]] := hom_space_finite_basis (@coordinate_basisP R m)
  (@coordinate_basisP R k).
have h := elliptic_ball_l2_add hub hEtaMeas hcM hoM haP.1 hcv.
apply: le_trans h _; rewrite lee_fin.
by move: hcva; lra.
Qed.

(** |DF| <= 2^(m+1) c^(-1) |eta|_{b,rho}, Federer 5.2.13, p. 551. *)
Let hL2 : (elliptic_l2_norm mu (Ht (D setT F)) <=
  (2 ^+ m.+1 / c)%:E * elliptic_ball_l2_norm b rho (Ht eta))%E.
Proof.
have h1 := hFP.2.2.1.
have h2 : (elliptic_l2_norm mu (Ht Om) <= (2 ^+ m * (2 * a))%:E)%E.
  apply: le_trans hOm.2.2.2 _; rewrite EFinM.
  by apply: lee_wpmul2l; [rewrite lee_fin exprn_ge0|exact: hOmegaL2].
have hDF0 := elliptic_gradient_hilbert_continuous hFP.1.
have hDFm := elliptic_whole_l2_from_class_zero hDF0.
have hn0 := elliptic_l2_norm_nonnegative hm hDFm.
rewrite haP.1 -EFinM.
case hv : (elliptic_l2_norm mu (Ht (D setT F))) hn0 h1=> [v| |]; last 2 first.
- move=> _; rewrite mulry gtr0_sg // mul1e=> h.
  by have := le_trans h h2; rewrite leye_eq.
- by rewrite leeNy_eq.
rewrite lee_fin=> hv0 h1.
have h3 := le_trans h1 h2; rewrite -EFinM lee_fin in h3.
have hE : 2 ^+ m.+1 / c * a = (2 ^+ m * (2 * a)) / c.
  by rewrite exprS; ring.
by rewrite lee_fin hE ler_pdivlMr // mulrC.
Qed.

(** The weak equation on U(b, rho), Federer 5.2.13, p. 551: since
    Omega - eta is constant on U(b, rho),
    int_{U(b,rho)} <DF(x) . D theta(x), Y> dL^m x = (eta, D theta)_{b,rho}
    for theta in D[U(b, rho), R^(n-m)]. *)
Let hWeak : forall theta : X -> Y,
  is_elliptic_system_test (U b rho) theta ->
  exists a : R,
    is_elliptic_energy (U b rho) (fun _ => Up) (D setT F)
      (D (U b rho) theta) a /\
    elliptic_ball_l2_pairing Q b rho (Ht eta) (Ht (D (U b rho) theta)) a%:E.
Proof.
move=> th hT.
have hTs := elliptic_test_whole_extension hT.
have [a' [hE hP]] := hFP.2.2.2 th hTs.
exists a'; split.
  have hE' := (elliptic_test_total_integral
    (Phi := fun x v => elliptic_form_value Up (D setT F x) v) a'%:E hTs
    (fun _ _ => Logic.I) (fun x _ => norm_full_domain_interior NX x)
    (fun x => bil0r (elliptic_form_symmetric_bilinear Up).1
    (D setT F x))).1 hE.
  apply: (elliptic_test_total_integral
    (Phi := fun x v => elliptic_form_value Up (D setT F x) v) a'%:E hT
    (fun x hx => hx) hInt
    (fun x => bil0r (elliptic_form_symmetric_bilinear Up).1
    (D setT F x))).2.
  exact: hE'.
apply/elliptic_ball_pairing_subset_integral.
apply: (elliptic_test_total_integral (Phi := fun x v => Q (eta x) v)
  a'%:E hT (fun x hx => hx) hInt
  (fun x => bil0r (inner_bilinear hH) (eta x))).2.
have hP' := (elliptic_total_pairing_integral_iff Q mu Om (D setT th)
  a'%:E).1 hP.
have hZ := elliptic_constant_divergence_zero (eta u) hT.
have hS := real_total_integral_add hm hP' hZ.
rewrite addr0 in hS.
suff -> : (fun x => Q (eta x) (D setT th x)) =
  (fun x => Q (Om x) (D setT th x) + Q (eta u) (D setT th x)) by [].
apply: funext=> x.
have hQ := inner_bilinear hH.
case: (pselect (U b rho x))=> hx.
  by rewrite (hOm.1 x (ltW hx)) /omega -(bilDl hQ) subrK.
have -> : D setT th x = 0 := (elliptic_test_restricted_gradient hT).2 x hx.
by rewrite !(bil0r hQ) addr0.
Qed.

(** Source for [federer_5_2_13_construction]: Federer 5.2.13, p. 551,
    the existence of F for the given Y, b, rho and eta. *)
Lemma federer_5_2_13_construction :
  exists F : X -> Y,
    norm_class GX GY setT F 1%N /\
    (holder_constant setT (D setT F : T -> TH) delta <=
      (9 * gamma0)%:E * holder_constant (B b rho) (eta : T -> TH) delta)%E /\
    (elliptic_l2_norm mu (Ht (D setT F)) <=
      (2 ^+ m.+1 / c)%:E * elliptic_ball_l2_norm b rho (Ht eta))%E /\
    forall theta : X -> Y,
      is_elliptic_system_test (U b rho) theta ->
      exists a : R,
        is_elliptic_energy (U b rho) (fun _ => Up) (D setT F)
          (D (U b rho) theta) a /\
        elliptic_ball_l2_pairing Q b rho (Ht eta)
          (Ht (D (U b rho) theta)) a%:E.
Proof. by exists F; split; [exact: hFP.1|split; [|split]]. Qed.
End Construction.

(** Source for [federer_5_2_13_of_solution_operator]: Federer 5.2.13,
    p. 551: if gamma_0 has the property
    [elliptic_solution_operator_property] (from 5.2.11 and 5.2.8(5)),
    then gamma = 9 gamma_0 has the property of 5.2.13. The factor 9
    comes from h_delta(Omega) <= 9 h_delta(omega) in 5.2.12. *)
Theorem federer_5_2_13_of_solution_operator (c M delta gamma0 : R) :
  (0 < m)%N -> 0 < delta -> delta <= 1 -> 0 <= gamma0 ->
  elliptic_solution_operator_property c M delta gamma0 ->
  @federer_5_2_13_property R m k c M delta (9 * gamma0).
Proof.
move=> hm0 hd0 hd1 hg0 hSol Up b rho eta hEll hUp hrho heta.
exact: (federer_5_2_13_construction hm0 hd0 hd1 hg0 hSol hEll hUp hrho heta).
Qed.
End Federer5213Assembly.
