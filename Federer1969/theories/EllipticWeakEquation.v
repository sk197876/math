(** Federer (1969), 5.2.11, p. 549: if Omega : R^m -> Hom(R^m, R^(n-m))
    satisfies a Hölder condition and has compact support, then
    F = Omega * DE = sum_i (e_i _| Omega) * D_i E satisfies
      int <DF(x) . D theta(x), Y> dL^m x = (Omega, D theta)
    for all theta in D(R^m, R^(n-m)). This discharges the hypothesis
    [federer_5_2_11_weak_equation] of Federer5213.v.
    Divergence: Federer proves the identity for Omega in D first, with
    chi = sum_i D_i(e_i _| Omega), and extends it by regularisation
    (5.2.8). We avoid the regularisation: with u_i = (e_i _| Omega) * E,
    of class 2 with L u_i = e_i _| Omega by 5.2.11(c), we have
    D_i u_i = (e_i _| Omega) * D_i E (5.2.7), so F = sum_i D_i u_i, and
      int Y[D(D_i u_i), D theta] = - int Y[D u_i, D(D_i theta)]
                                 = int (e_i _| Omega) . D_i theta
    by one integration by parts in the i-th coordinate and the formula
    of 5.2.11, p. 547, applied to the test function D_i theta. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric
  InnerNormInequalities GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormOpenDomainLaws
  NormDifferentialArithmetic NormDifferentialLinear NormPartialDerivative
  CurrentMapDifferential MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP RealSubsetIntegralGraph EllipticPairingGraphs
  SymmetricForms SymmetricOperatorNorm MeasureUP PartialFunctionUP
  PartialFunctionBasic EuclideanLebesgueDimensions RealPower HolderConstant
  HolderConstantCalculus EllipticL2 EllipticSystemForms
  EuclideanCoordinateTopology EuclideanCoordinateMetric SphereIntegralParametric
  LaplacianConvolutionCritical PowerCantorProductScalar EllipticSymbolProfile
  EllipticHessian EllipticIntegrationByParts EllipticElementarySolution
  EllipticConvolutionSolution Federer5214Lemmas FrozenSystemStatements
  GradientKernelConvolution EllipticGradientColumns Federer5213
  EllipticGradientDerivative EllipticEnergyTransfer EllipticEnergySums.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeakEquation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation e := (@coordinate_basis R m).
Local Notation vb := (@coordinate_basis R k).

Let hInt (x : X) : norm_domain_interior NX setT x :=
  norm_full_domain_interior NX x.

Let norm_sum_le (I : Type) (s : seq I) (v : I -> Y) :
  NY (\sum_(p <- s) v p) <= \sum_(p <- s) NY (v p).
Proof.
elim: s=> [|p s ih]; first by rewrite !big_nil inner_norm0.
rewrite !big_cons; apply: le_trans (inner_norm_triangle hY _ _) _.
exact: lerD.
Qed.

Let column_bound (L : H) (i : 'I_m) : NY (L (e i)) <= k%:R * NH L.
Proof.
rewrite -{1}(euclidean_coordinate_expansion (L (e i))).
apply: le_trans (norm_sum_le _ _) _.
have -> : k%:R * NH L = \sum_(l < k) NH L.
  by rewrite sumr_const card_ord mulr_natl.
apply: ler_sum=> l _.
rewrite inner_normZ euclidean_coordinate_unit_norm mulr1.
exact: hom_entry_le_norm.
Qed.

Let hom_sub_apply (L L' : H) (v : X) : (L - L') v = L v - L' v.
Proof.
have -> : L - L' = L + (-1) *: L' by rewrite scaleN1r.
by rewrite hom_addE hom_scaleE scaleN1r.
Qed.

(** Source for [holder_exponent_unit]: Federer 5.2.1, p. 532: a
    bounded map satisfying a Hölder condition with exponent delta > 0
    satisfies one with exponent min(delta, 1). *)
Lemma holder_exponent_unit (f : X -> Y) (r beta delta : R) :
  0 < delta -> 0 <= beta ->
  (forall x y, NY (f x - f y) <= beta * real_power (NX (x - y)) delta) ->
  (forall x, r < NX x -> f x = 0) ->
  exists beta' : R, 0 <= beta' /\ forall x y,
    NY (f x - f y) <= beta' * real_power (NX (x - y)) (Num.min delta 1).
Proof.
move=> hd0 hBeta hHol hOff.
have [[M [hM hBound]] _] := holder_compact_bounded GY hd0 hBeta hHol hOff.
have hd1 : 0 < Num.min delta 1 by rewrite lt_min hd0 ltr01.
exists (beta + 2 * M); split; first by apply: addr_ge0=> //; lra.
move=> x y.
have hp0 := real_power_nonnegative (NX (x - y)) (Num.min delta 1).
have [ht|ht] := leP (NX (x - y)) 1.
  have [hxy|hxy] := eqVneq (x - y) 0.
    have -> : x = y by apply/eqP; rewrite -subr_eq0 hxy.
    rewrite subrr inner_norm0; apply: mulr_ge0; first lra.
    exact: real_power_nonnegative.
  have hpos : 0 < NX (x - y) by rewrite inner_norm_gt0.
  apply: le_trans (hHol x y) _.
  have h' : real_power (NX (x - y)) delta <=
      real_power (NX (x - y)) (Num.min delta 1).
    by apply: real_power_exponent_order_positive_unit_base;
      rewrite // ge_min lexx.
  apply: le_trans (ler_wpM2l hBeta h') _.
  by apply: ler_wpM2r=> //; lra.
have h1 : 1 <= real_power (NX (x - y)) (Num.min delta 1).
  have h := real_power_monotone ler01 (ltW ht) hd1.
  by rewrite real_power_one_base in h.
have hT := inner_norm_triangle hY (f x) (- f y).
rewrite inner_normN in hT.
have := hBound x; have := hBound y.
have := hBeta; nra.
Qed.

(** Source for [federer_5_2_11_weak_equation_holds]: Federer 5.2.11,
    p. 549: the convolution Omega * DE satisfies the weak equation
      int <D(Omega * DE)(x) . D theta(x), Y> dL^m x = (Omega, D theta)
    for every theta in D(R^m, R^(n-m)), whenever Omega satisfies a
    Hölder condition and has compact support; that is, the hypothesis
    [federer_5_2_11_weak_equation] holds for every c. *)
Theorem federer_5_2_11_weak_equation_holds (c : R) :
  (0 < m)%N -> @federer_5_2_11_weak_equation R m k c.
Proof.
move=> hm Up Om delta F hUp hd0 hOmH [r0 hr0] [g [hg hFg]] hF1 th hth.
have [hb _] := holder_constant_finite_value hOmH.
set beta := fine _ in hb.
pose chi (i : 'I_m) (x : X) : Y := Om x (e i).
have hHol i x y : NY (chi i x - chi i y) <=
    (k%:R * beta) * real_power (NX (x - y)) delta.
  rewrite /chi -hom_sub_apply; apply: le_trans (column_bound _ i) _.
  rewrite -mulrA; apply: ler_wpM2l; first exact: ler0n.
  by have := hb.2 x y Logic.I Logic.I; rewrite !inner_metric_distanceE.
have hkb : 0 <= k%:R * beta by apply: mulr_ge0; [exact: ler0n | exact: hb.1].
have hOff i x : r0 < NX x -> chi i x = 0.
  by move=> hx; rewrite /chi hr0 // hom_zeroE.
have hU i : exists u : X -> Y,
    is_elliptic_operator_value Up setT u (chi i) /\
    forall x, D setT u x (e i) = g i x.
  have [b' [hb' hH']] := holder_exponent_unit hd0 hkb (hHol i) (hOff i).
  have hD : 0 < Num.min delta 1 <= 1.
    by rewrite lt_min hd0 ltr01 ge_min lexx orbT.
  have [[u hu] hL] := federer_5_2_11_convolution_solution hm hUp hD hb' hH'
    (hOff i).
  have [_ hDu] := federer_5_2_11_gradient_convolution_derivative hm hUp hD
    hb' hH' (hOff i) hu (hg i).
  by exists u; split; [exact: hL u hu | exact: hDu].
have [u hu] := choice hU.
have hu2 i : norm_class GX GY setT (u i) 2 := (hu i).1.1.
pose eta (i : 'I_m) (x : X) : Y := D setT (u i) x (e i).
have hFeta : F = (fun x => \sum_i eta i x).
  apply: funext=> x; rewrite hFg.
  by apply: eq_bigr=> i _; rewrite /eta (hu i).2.
have heta1 i : norm_class GX GY setT (eta i) 1%N.
  have h := norm_class_postcompose_linear GY
    (@hom_evaluation_bounded R m k (e i))
    (elliptic_hilbert_differential_class (hu2 i)).
  have -> : eta i = (fun x => @hom_evaluation R m k (e i) (D setT (u i) x)).
    by apply: funext=> x; rewrite hom_evaluationE.
  exact: h.
have hDF x : D setT F x = \sum_i D setT (eta i) x.
  apply: current_map_differential_unique; rewrite hFeta.
  elim: (index_enum 'I_m)=> [|j s ih].
    have -> : (fun x : X => \sum_(i <- [::]) eta i x) = (fun _ => 0).
      by apply: funext=> z; rewrite big_nil.
    by rewrite big_nil; exact: (norm_differential_constant GX GY 0 (hInt x)).
  have -> : (fun z => \sum_(i <- j :: s) eta i z) =
      (fun z => eta j z + \sum_(i <- s) eta i z).
    by apply: funext=> z; rewrite big_cons.
  rewrite big_cons; apply: (norm_differential_add GY _ ih).
  exact: elliptic_class_one_current_differential (heta1 j) Logic.I.
have hT i : exists b : R,
    is_elliptic_energy setT (fun _ => Up) (D setT (eta i)) (D setT th) b /\
    is_measure_integral mu (real_total_integrand
      (fun x => dotY (chi i x) (D setT th x (e i)))) b%:E.
  have [b [hb1 hb2]] := federer_5_2_11_energy_partial_transfer Up i
    (hu2 i) hth.
  have hti := elliptic_system_test_partial i hth.
  have [b' [hb'1 hb'2]] := federer_5_2_11_integration_by_parts (hu2 i) hti
    (hu i).1.
  have hbb := elliptic_energy_unique hb'1 hb2.
  exists b; split; first exact: hb1.
  by move: hb'2; rewrite hbb opprK.
have [b hb'] := choice hT.
exists (\sum_i b i); split.
  have -> : D setT F = (fun x => \sum_i D setT (eta i) x).
    by apply: funext=> x; exact: hDF x.
  by apply: elliptic_energy_big=> i; exact: (hb' i).1.
by apply: elliptic_pairing_coordinates=> i; exact: (hb' i).2.
Qed.

End WeakEquation.
