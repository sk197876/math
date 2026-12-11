(** Gilbarg and Trudinger (2001), §7.3, (7.18), pp. 150–151, and §7.5,
    p. 154, for the product of a function of W^{1,p}(Omega) with a smooth
    function zeta having compact support in Omega. The product lies in
    W^{1,p}_0(Omega) with D(zeta v) = zeta Dv + v Dzeta, in scalar and in
    vector form (§7.5, p. 153). The cutoff zeta is realised as a test of
    D(Omega), Federer 4.1.1, pp. 343–345; tests are bounded and Borel
    measurable, as in the proof of Lemma 7.24, p. 169. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  EuclideanDistributionMeasureContext NormDifferentialUP NormDifferentialLocal
  NormBoundedLinearTopology NormClassOneUP NormClassOneRestriction
  NormClassOneDirectionalField NormClassZeroTopology NormCompactFunctionBound
  NormRegularity NormHigherCurveDerivativeUP LocalUniquenessExample
  FiniteCoordinates Distributions DistributionIteratedDerivative
  SymmetricMonomialTuples SmoothCompactSet SmoothTestEvaluation
  SmoothTestRealisation RealMetricBackground TopologicalBorel MeasureUP
  MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  MeasureLpAlmostEquality TotalScalarLpUP TotalScalarLpClosure
  TotalScalarArithmetic SymmetricMultiIndices.
From GT2001 Require Import WeakDerivative SobolevSpaces
  SobolevTraceGradientApproximation SobolevFirstOrderTest
  SobolevClassicalDerivative SobolevLocalIntegrability
  WeakDerivativeRepresentative SobolevSmoothProduct SobolevVectorMaps
  SobolevCompactZeroTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestBounds.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation ex := (@coordinate_basis R n).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS W hW).
Local Notation hD :=
  (@distribution_smooth_derivative_laws R X R^o NX NS GX GS W hW).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX
  GS W hW E ev hE D hD).
Local Notation oi := (@gt_one_coordinate_multiindex n).
Local Notation diff j theta :=
  (tv (Q (symmetric_monomial_tuple ex (oi j)) theta)).

(** Source for [gt_7_24_test_bounded_measurable]: a test of D(Omega) is
    bounded and Borel measurable, as in the proof of Lemma 7.24, p. 169;
    the bound is that of a continuous function on its compact support,
    Federer 2.2.16, p. 66 (here [norm_class_zero_compact_bounded]). *)
Theorem gt_7_24_test_bounded_measurable (theta : DT) :
  (exists B : R, 0 <= B /\ forall x, `|tv theta x| <= B) /\
  is_measure_measurable_function (measure_restrict Leb (W : set T))
    (total_scalar_function (tv theta)).
Proof.
have [C [Dt [_ [hOff hClass]]]] :=
  @gt_7_22_smooth_test_whole_extension R n W hW theta.
have hZero := norm_class_one_zero hClass.
have [B [hB hBnd]] := @norm_class_zero_compact_bounded R X R^o NX NS GX GS
  setT (smooth_compact_carrier C) (tv theta) (smooth_compact_is_compact C)
  (fun _ _ => Logic.I) hZero.
split.
  exists B; split; first exact: ltW hB.
  move=> x; case: (pselect (smooth_compact_carrier C x))=> hx.
    exact: hBnd x hx.
  by rewrite hOff // normr0 ltW.
have hCont : continuous (fun x : T => (tv theta x : RT)).
  move=> x; exact (continuous_comp (@euclidean_distribution_inner_to_norm R n x)
    (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT (tv theta) x
      hZero Logic.I)).
have hMW := measure_restrict_is_measure hLeb (W : set T).
constructor.
- rewrite partial_function_total_domain.
  exact: measure_almost_everywhere_true hMW.
move=> V hV; rewrite partial_function_total_preimage.
apply: measure_restrict_measurable.
exact: (@euclidean_borel_measurable R n _ (open_borel_set
  ((@continuousP T RT (fun x => (tv theta x : RT))).1 hCont V hV))).
Qed.

(** Source for [gt_7_22_test_differential_field]: a test of D(Omega) is
    of class one with partial derivatives the tests D_j theta, Federer
    4.1.1, pp. 343–345; outside Omega both vanish. *)
Theorem gt_7_22_test_differential_field (theta : DT) :
  exists P : X -> Hom X R^o,
    is_norm_class_one_field NX NS W (tv theta) P /\
    forall j x, P x (ex j) = diff j theta x.
Proof.
have [C0 [Lf [hCW [hOff hL]]]] :=
  @gt_7_22_smooth_test_whole_extension R n W hW theta.
have hLD x : has_norm_differential NX NS setT (tv theta) x (Lf x).
  exact: (@norm_class_one_differential R X R^o NX NS setT _ _ hL x Logic.I).
exists Lf; split.
  exact: (@norm_class_one_field_open_restriction R X R^o NX NS setT W _ _
    (fun _ _ => Logic.I) hW hL).
move=> j x.
case: (pselect (W x))=> hx.
  have hLW := @norm_differential_restrict R X R^o NX NS setT W
    (tv theta) x (Lf x) (fun _ _ => Logic.I) (@hW x hx) (hLD x).
  by rewrite (@gt_7_22_first_test_derivative R n W hW theta j x (Lf x) hx hLW).
have hCx : ~ smooth_compact_carrier C0 x by move=> h; exact: hx (hCW x h).
rewrite (@norm_differential_zero_off_compact R X R^o NX NS GX GS C0 _ Lf hOff
  hLD x hCx) hom_zeroE.
by symmetry; exact: (smooth_test_value_outside hE _ hx).
Qed.
End TestBounds.

Section CutoffProduct.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation ex := (@coordinate_basis R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD :=
  (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX
  GS U hU E ev hE D hD).
Local Notation oi := (@gt_one_coordinate_multiindex n).
Local Notation diff j theta :=
  (tv (Q (symmetric_monomial_tuple ex (oi j)) theta)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation L p := (total_scalar_lp mu p%:E).
Local Notation M f :=
  (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation Weak a f v := (@has_weak_derivative R n U hU 1%N a f v).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT = mass%:E).
Variables (zeta : X -> R^o) (Dz : X -> Hom X R^o) (K : set XT).
Hypotheses (hK : compact K) (hKU : K `<=` U)
  (hZ : norm_class_all_orders GX GS U zeta)
  (hDz : is_norm_class_one_field NX NS U zeta Dz)
  (hZ0 : forall x, ~ K x -> zeta x = 0).

(** Source for [cutoff_domain_measurable]: the open set Omega is
    Lebesgue measurable, Federer 4.1.1, p. 346. *)
Local Lemma cutoff_domain_measurable : measure_measurable Leb (U : set T).
Proof.
have hOpen : @open XT U.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX GX U x).1 (@hU x hx).
exact: (@euclidean_distribution_measure_open R n U hOpen).
Qed.

(** Source for [bounded_multiply_lp]: a bounded measurable multiplier
    preserves L^p, Gilbarg and Trudinger, §7.1, p. 145; as in the proof
    of (7.18), p. 150. *)
Local Lemma bounded_multiply_lp (a f : X -> R) B :
  0 <= B -> (forall x, `|a x| <= B) -> M a -> L p f -> L p (fun x => a x * f x).
Proof.
move=> hB hBound hA hf.
have hBf := @total_scalar_lp_scale R T mu hMu p%:E B f hf.
have hAf := @measurable_total_scalar_product R T mu hMu a f hA hf.2.1.
apply: (@total_scalar_lp_domination R T mu hMu p%:E _ _ hBf hAf)=> x.
by rewrite !normrM (ger0_norm hB); exact: (ler_wpM2r (normr_ge0 _) (hBound x)).
Qed.

(** Source for [derivative_representative]: a weak derivative may be
    changed on a null set, (7.16), p. 149; here outside Omega. *)
Local Lemma derivative_representative (a : symmetric_indices n 1)
    (f g g' : X -> R) :
  Weak a f g -> L p g -> (forall x, U x -> g x = g' x) -> Weak a f g' /\ L p g'.
Proof.
move=> hW hg hE.
have hUM := cutoff_domain_measurable.
have hAE : measure_almost_everywhere mu [set x | g x = g' x].
  apply: (measure_almost_everywhere_mono hMu _
    (measure_restrict_almost_everywhere_set hLeb (U : set T)))=> x hx /=.
  exact: hE x hx.
have hg' : L p g'.
  apply: (@total_scalar_lp_finite_equivalence R T mu hMu p g').2.
  apply: (@measure_lp_function_almost_equal R T R^o NS GS mu hMu p _ _
    ((@total_scalar_lp_finite_equivalence R T mu hMu p _).1 hg)).
  apply: (measure_almost_everywhere_mono hMu _ hAE)=> x hx.
  by exists (g x); split=> //=; rewrite hx.
split=> //.
exact: (@gt_7_16_weak_derivative_change_representative R n 1 U hU hUM a f g g'
  hW (@gt_7_22_lp_locally_integrable R n U p mass g' hp hMass0 hMass hg') hAE).
Qed.

(** Source for [gt_7_5_cutoff_test]: a smooth function with compact
    support in Omega is the value of a test of D(Omega), Federer 4.1.1,
    pp. 343–345 ([smooth_test_realisation]); outside Omega both vanish. *)
Theorem gt_7_5_cutoff_test :
  exists theta : DT, (forall x, tv theta x = zeta x) /\
    forall j x, U x -> diff j theta x = Dz x (ex j).
Proof.
pose KS := @Build_smooth_compact_set R X NX GX U K hKU hK.
have hOff : forall x, ~ smooth_compact_carrier KS x -> zeta x = 0 := hZ0.
have [theta hT] := smooth_test_realisation hE hZ hOff.
exists theta; split.
  move=> x; case: (pselect (U x))=> hx; first exact: hT x hx.
  have hKx : ~ K x by move=> h; apply: hx; exact: hKU x h.
  rewrite hZ0 //; exact: (smooth_test_value_outside hE theta hx).
move=> j x hx.
apply: (@gt_7_22_first_test_derivative R n U hU theta j x (Dz x) hx).
apply: (norm_differential_domain_agreement GX _
  (norm_class_one_differential hDz hx)).
by move=> y hy; symmetry; exact: hT y hy.
Qed.

(** Source for [gt_7_18_cutoff_product]: (7.18), pp. 150–151: for
    zeta smooth with compact support in Omega and v in W^{1,p}(Omega),
    zeta v lies in W^{1,p}(Omega) and D_j(zeta v) = zeta D_j v + v D_j zeta. *)
Theorem gt_7_18_cutoff_product (v : X -> R) (w : 'I_n -> X -> R) :
  L p v -> (forall j, Weak (oi j) v (w j) /\ L p (w j)) ->
  L p (fun x => zeta x * v x) /\
  forall j, Weak (oi j) (fun x => zeta x * v x)
      (fun x => zeta x * w j x + Dz x (ex j) * v x) /\
    L p (fun x => zeta x * w j x + Dz x (ex j) * v x).
Proof.
move=> hv hw.
have hUM := cutoff_domain_measurable.
have [theta [hT hdT]] := gt_7_5_cutoff_test.
have eZ : zeta = tv theta by apply: funext=> x; rewrite hT.
rewrite eZ.
have [[B [hB hBnd]] hMT] := @gt_7_24_test_bounded_measurable R n U hU theta.
have [Pt [hPt hPtE]] := @gt_7_22_test_differential_field R n U hU theta.
have hA : norm_class_all_orders GX GS U (tv theta) :=
  smooth_test_value_smooth hE theta.
split; first exact: bounded_multiply_lp hB hBnd hMT hv.
move=> j.
have [[Cj [hCj hCjBnd]] hMj] := @gt_7_24_test_bounded_measurable R n U hU
  (Q (symmetric_monomial_tuple ex (oi j)) theta).
have ePt : (fun x => Pt x (ex j)) = (fun x => diff j theta x).
  by apply: funext=> x; exact: hPtE.
have hCPt x : `|Pt x (ex j)| <= Cj by rewrite hPtE; exact: hCjBnd.
have hMPt : M (fun x => Pt x (ex j)) by rewrite ePt.
have [_ [hL2 hW2]] := @gt_7_18_weak_smooth_coefficient_product R n U hU hUM p
  mass hp hMass0 hMass (tv theta) v (w j) Pt j B Cj hA hPt hB hCj hBnd hCPt
  hMT hMPt hv (hw j).2 (hw j).1.
apply: (derivative_representative hW2 hL2)=> x hx.
by rewrite hPtE hdT.
Qed.

(** Source for [gt_7_5_cutoff_product_zero_trace]: §7.5, p. 154: the
    product zeta v has compact support in Omega, hence lies in
    W^{1,p}_0(Omega) by [gt_7_5_compact_support_zero_trace]. *)
Theorem gt_7_5_cutoff_product_zero_trace (v : X -> R) (w : 'I_n -> X -> R) :
  L p v -> (forall j, Weak (oi j) v (w j) /\ L p (w j)) ->
  @in_zero_trace_sobolev_space R n U hU 1%N p (fun x => zeta x * v x).
Proof.
move=> hv hw.
have [hL hW] := gt_7_18_cutoff_product hv hw.
apply: (@gt_7_5_compact_support_zero_trace R n U hU p mass K _
  (fun j x => zeta x * w j x + Dz x (ex j) * v x) hp hMass0 hMass hK hKU _
  hL hW).
by move=> x _ hx; rewrite hZ0 // mul0r.
Qed.

Variable k : nat.
Local Notation Y := (R_n R k).

(** Source for [gt_7_5_cutoff_product_differential]: the differential
    D(zeta u) = zeta Du + Dzeta . u of the product with a map into R^k,
    (7.18), p. 150, in the linear-map form of §7.5, p. 153; the second
    term is the rank-one map h -> Dzeta(h) u. *)
Definition gt_7_5_cutoff_product_differential (u : X -> Y) (Du : X -> Hom X Y)
    (x : X) : Hom X Y :=
  zeta x *: Du x + hom_comp (scalar_coefficient_linear_map (u x)) (Dz x).

(** Source for [gt_7_5_cutoff_product_differentialE]: the coordinates of
    the differential of the product, (7.18), p. 150. *)
Lemma gt_7_5_cutoff_product_differentialE (u : X -> Y) (Du : X -> Hom X Y)
    x i j :
  gt_7_5_cutoff_product_differential u Du x (ex i) j =
  zeta x * Du x (ex i) j + Dz x (ex i) * u x j.
Proof.
by rewrite /gt_7_5_cutoff_product_differential hom_addE hom_scaleE hom_compE
  !ffunE.
Qed.

(** Source for [gt_7_5_vector_cutoff_product]: (7.18), p. 150, and
    §7.5, p. 154, applied to each coordinate of a map into R^k: for u in
    W^{1,p}(Omega, R^k) the product zeta u lies in W^{1,p}_0(Omega, R^k);
    every map equal on Omega to zeta Du + Dzeta . u is a weak
    differential. *)
Theorem gt_7_5_vector_cutoff_product (u : X -> Y) (Du Dpsi : X -> Hom X Y) :
  is_vector_sobolev_map hU p u Du ->
  (forall x i j, U x ->
    Dpsi x (ex i) j = zeta x * Du x (ex i) j + Dz x (ex i) * u x j) ->
  is_vector_zero_trace_sobolev_map hU p (fun x => zeta x *: u x) Dpsi.
Proof.
move=> [hW hL] hDpsi.
have ec j : vector_coordinate_function (fun x => zeta x *: u x) j =
    (fun x => zeta x * vector_coordinate_function u j x).
  by apply: funext=> x; rewrite /vector_coordinate_function ffunE.
have hProd j := gt_7_18_cutoff_product (hL j).1
  (fun i => conj (hW i j) ((hL j).2 i)).
have hPart i j :
    Weak (oi i) (vector_coordinate_function (fun x => zeta x *: u x) j)
      (vector_weak_partial Dpsi i j) /\ L p (vector_weak_partial Dpsi i j).
  rewrite ec; have [_ hPj] := hProd j; have [hWij hLij] := hPj i.
  apply: (derivative_representative hWij hLij)=> x hx.
  by rewrite /vector_weak_partial hDpsi.
split; last first.
  move=> j; rewrite ec.
  exact: (gt_7_5_cutoff_product_zero_trace (hL j).1
    (fun i => conj (hW i j) ((hL j).2 i))).
split; first by move=> i j; exact: (hPart i j).1.
move=> j; split; first by rewrite ec; exact: (hProd j).1.
by move=> i; exact: (hPart i j).2.
Qed.
End CutoffProduct.
