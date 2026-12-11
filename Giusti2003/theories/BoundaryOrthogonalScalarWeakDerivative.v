(** Giusti (2003), section 8.5 and Theorem 10.3. Test the
    rotated weak derivative with the rotated compact test, using
    the linearity of the directional derivative and Lebesgue
    invariance. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanOrthogonalAdjointInverse
  EuclideanRectangularAdjoint OrthogonalMaps FiniteCoordinates SphereIntegralParametric
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  Distributions SymmetricMonomialTuples DistributionIteratedDerivative
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity RestrictedTotalLone MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction
  TotalScalarLpUP TotalScalarLpFiniteSeminorm MeasurableFunctionUP MeasurableTotalBasic
  SummableRealFunctionUP SummableRealArithmetic EllipticFiniteTestIntegrals.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLocalIntegrability.
From Giusti2003 Require Import BoundaryScalarPairingMoment BoundaryCoordinateSquareMoment.
From Giusti2003 Require Import BoundaryOrthogonalPatchIntegral BoundaryScalarMeasurePullback
  BoundaryOrthogonalScalarTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalScalarWeakDerivative.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation e := (@coordinate_basis R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dot dot (hom_as_linear Q).
Local Notation inv := (euclidean_rectangular_adjoint Q).
Local Notation q := (hom_as_linear Q : T -> T).
Variable P : set T.
Hypotheses (hP : forall x, P x -> norm_domain_interior NX P x)
  (hPM : measure_measurable Leb P).
Local Notation U := (q @` P).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation SI W f a := (is_measure_subset_integral Leb W (real_total_integrand f) a%:E).
Local Notation L gamma := (total_scalar_lp gamma (2:R)%:E).
Local Notation N gamma := (finite_total_scalar_lp_norm gamma (2:R)%:E).
Local Notation M f := (is_measure_measurable_function (mu P) (total_scalar_function f)).
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation D W hW := (@distribution_smooth_derivatives R X R^o NX NS GX GS W hW).
Local Notation hD W hW := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS W hW).
Local Notation iter W hW := (@distribution_test_iterated_derivative R X R^o NX NS GX GS W hW
  (E W hW) (ev W hW) (hE W hW) (D W hW) (hD W hW)).
Local Notation deriv W hW i theta := (tv W hW
  (iter W hW (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)) theta)).
Variable mass : R.
Hypotheses (hm0 : 0 <= mass) (hmE : mu P setT=mass%:E).
Variables (f : X -> R) (w : 'I_m -> X -> R).
Hypotheses (hf : L (mu U) f)
  (hw : forall j, L (mu U) (w j) /\ @has_weak_derivative R m U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)).
Local Notation wvec x := ([ffun l => w l x] : X).

Local Lemma orthogonal_patch_integrand_agree (f0 g0 : T -> R) a :
  (forall x, P x -> f0 x=g0 x) -> I (mu P) f0 a -> I (mu P) g0 a.
Proof.
move=> he hf0.
apply: (@measure_integral_almost_equal R T (mu P) (hm P) _ _ _ hf0).
apply: (@measure_almost_everywhere_mono R T (mu P) (hm P) _ _ _
  (@measure_restrict_almost_everywhere_set R T Leb hLeb P))=> x hx.
by exists ((g0 x)%:E); rewrite !real_total_integrand_graph (@he x hx).
Qed.

Theorem giusti_10_3_orthogonal_scalar_weak_pullback i :
  let v x := dot (wvec (Q x)) (Q (e i)) in
  L (mu P) (fun x => f (Q x)) /\ L (mu P) v /\
  (exists a, I (mu P) (fun x => (v x)^+2) a /\ 0 <= a <= \sum_j (N (mu U) (w j))^+2) /\
  @has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex i) (fun x => f (Q x)) v.
Proof.
move=> v.
have hInvQ := @euclidean_orthogonal_adjoint_cancel R m Q hQ.
have hInj := @orthogonal_map_injective R X X dot dot hX hX (hom_as_linear Q) hQ.
have hPush := @giusti_10_3_orthogonal_patch_pushforward R m (hom_as_linear Q) hQ P.
have hLp z := @giusti_8_5_scalar_measure_pullback_ltwo R T T q (mu P) (mu U) (hm P) (hm U) hInj hPush z.
have hF := (hLp f hf).1.
have hM j : M (fun x => wvec (Q x) j).
  have eF : (fun x => wvec (Q x) j) = fun x => w j (Q x) by apply: funext=> x; rewrite ffunE.
  by rewrite eF; exact: (hLp (w j) (hw j).1).1.2.1.
pose t := \sum_j (N (mu U) (w j))^+2.
have ht := @giusti_10_3_coordinate_lp_square_moment R T m (mu U) (hm U) w (fun j => (hw j).1).
have hCh z a := (@giusti_10_3_orthogonal_patch_integral R m (hom_as_linear Q) hQ P z (a:R)%:E).2.
have hOne : NX (Q (e i)) = 1.
  have h := @orthogonal_map_norm R X X dot dot hX hX (hom_as_linear Q) hQ (e i).
  by change (NX (Q (e i)) = NX (e i)) in h; rewrite h coordinate_basis_inner_norm.
have [hV [a [ha hA]]] := @giusti_10_3_scalar_pairing_ltwo R T m (mu P) (hm P)
  (fun x => wvec (Q x)) (fun _ => Q (e i)) 1 t hM
  (fun j => @measurable_total_constant R T ST (mu P) (hm P) (Q (e i) j))
  ltac:(by move=> x; rewrite hOne) ler01 (hCh _ _ ht).
split=> //; split=> //; split.
- by exists a; rewrite expr1n mul1r in hA.
have hLoc z (hz : L (mu P) z) : @locally_integrable R m P z :=
  @gt_7_22_lp_locally_integrable R m P 2 mass z ltac:(by rewrite ltr1n) hm0 hmE hz.
split; [exact: hLoc _ hF | exact: hLoc _ hV | move=> theta].
have [psi [ePsi hPsi]] := @giusti_10_3_orthogonal_scalar_test R m Q hQ P hP hU theta.
pose c j := Q (e i) j.
have hEach j : exists b, SI U (fun x => f x * deriv U hU j psi x) b /\
    SI U (fun x => w j x*tv U hU psi x) (-b).
  have [_ _ hTest] := (hw j).2.
  have [b [h0 h1]] := hTest psi.
  by exists b; rewrite expr1 mulN1r in h1.
have [b hb] := choice hEach.
have hSubP z a := @restricted_integral_zero_extension_iff R T Leb hLeb P (real_total_integrand z) (a:R)%:E hPM.
have hSubU z a := @restricted_integral_zero_extension_iff R T Leb hLeb U (real_total_integrand z) (a:R)%:E hUM.
have hLeft := @elliptic_finite_test_integrals_sum R T (mu U) (hm U) 'I_m
  (fun j x => c j*(f x*deriv U hU j psi x)) (fun j => c j*b j)
  (fun j => @real_total_integral_scale R T (mu U) (hm U) _ _ (c j) ((hSubU _ _).2 (hb j).1)).
have hRight := @elliptic_finite_test_integrals_sum R T (mu U) (hm U) 'I_m
  (fun j x => c j*(w j x*tv U hU psi x)) (fun j => c j*(-b j))
  (fun j => @real_total_integral_scale R T (mu U) (hm U) _ _ (c j) ((hSubU _ _).2 (hb j).2)).
pose tL x := \sum_j c j*(f x*deriv U hU j psi x).
pose tR x := \sum_j c j*(w j x*tv U hU psi x).
pose s := \sum_j c j*b j.
have eR : (\sum_j c j*(-b j)) = -s.
  rewrite /s -sumrN.
  by apply: eq_bigr=> j _; rewrite mulrN.
rewrite eR in hRight.
exists s; split.
- apply: (hSubP _ _).1.
  apply: (@orthogonal_patch_integrand_agree (fun x => tL (Q x)) _ _ _ (hCh _ _ hLeft))=> x hx.
  rewrite /tL (@hPsi x i hx) mulr_sumr.
  apply: eq_bigr=> j _.
  change (c j*(f (Q x)*deriv U hU j psi (Q x)) = f (Q x)*(c j*deriv U hU j psi (Q x))).
  by rewrite mulrCA.
rewrite expr1 mulN1r.
apply: (hSubP _ _).1.
apply: (@orthogonal_patch_integrand_agree (fun x => tR (Q x)) _ _ _ (hCh _ _ hRight))=> x _.
rewrite /tR ePsi hInvQ /v /euclidean_inner_product mulr_suml.
apply: eq_bigr=> j _.
rewrite ffunE.
change (c j*(w j (Q x)*tv P hP theta x) = w j (Q x)*c j*tv P hP theta x).
by rewrite mulrA [c j*w j (Q x)]mulrC.
Qed.
End BoundaryOrthogonalScalarWeakDerivative.
