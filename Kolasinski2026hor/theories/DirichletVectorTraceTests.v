(** MK2, Lemma 6.11, p. 18. The zero-trace scalar
    approximants give compact vector tests in the quadratic
    energy space of Menne (2013), 3.2. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  InnerMetric InnerNorm InnerNormTopologyAdapters InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP FiniteCoordinates Hom EllipticCoordinateEnergy Distributions SymmetricMultiIndices SymmetricMonomialTuples
  DistributionIteratedDerivative CurrentMapDifferential EllipticSystemForms EllipticWeakEquation EllipticTestExtension
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction MeasureIntegralUP
  MeasureIntegralAlmostEquality SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP
  MeasureAlmostEquality MeasurableAlmostModification
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP ExtendedRealOrderLimit RealErrorOrderLimit RealScalarOrderLimits ReciprocalSequenceLimits.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevTraceGradientApproximation SobolevGradientLength.
From Giusti2003 Require Import DirichletVectorTestAssembly DirichletGradientAssembly DirichletEuclideanMeasurability.
From MK2 Require Import DirichletScalarTraceTests DirichletGradientLength DirichletQuadraticApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVectorTraceTests.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hUM : measure_measurable Leb U).
Variables p mass : R.
Hypotheses (hp : 2 <= p) (hMass : 0 <= mass).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Hypothesis hVol : mu setT=mass%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation diff := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation c i := (gt_one_coordinate_multiindex i).
Local Notation d i phi := (tv (diff (symmetric_monomial_tuple e (c i)) phi)).
Local Notation Tr := (@in_zero_trace_sobolev_space R m U hU 1%N p).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Local Notation D phi := (@current_map_differential R m k U phi).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Lim z := (extended_order_limit (fun i => (z i)%:E) 0).

Theorem mk2_6_11_quadratic_compact_tests_of_trace (u : X -> Y) (F : X -> H) :
  (forall j, L (fun x => u x j) /\ Tr (fun x => u x j)) ->
  (forall i j, L (fun x => F x (e i) j) /\ has_weak_derivative hU (c i) (fun x => u x j) (fun x => F x (e i) j)) ->
  exists (phi : nat -> X -> Y) (a b : nat -> R),
    (forall n, is_elliptic_system_test U (phi n)) /\
    (forall n, M YT (fun x => phi n x-u x) /\ I (fun x => (NY (phi n x-u x))^+2) (a n)) /\
    (forall n, M HT (fun x => D (phi n) x-F x) /\ I (fun x => (NH (D (phi n) x-F x))^+2) (b n)) /\
    Lim a /\ Lim b.
Proof.
move=> hu hF.
have hp1 : 1 < p := lt_le_trans (ltr1n R 2) hp.
pose c0 n : R := (n.+1%:R)^-1.
have hc n : 0 < c0 n by rewrite /c0 invr_gt0 ltr0n.
pose Good n j (theta : DT) :=
  L (tv theta) /\ (forall i, L (d i theta)) /\
  N (fun x => tv theta x-u x j) < c0 n /\
  forall i, N (fun x => d i theta x-F x (e i) j) < c0 n.
have hPick n : exists theta : 'I_k -> DT, forall j, Good n j (theta j).
  have hEach j := @mk2_6_11_scalar_compact_tests_of_trace R m U hU hUM p mass hp1 hMass hVol
    (fun x => u x j) (fun i x => F x (e i) j) (hu j).2 (fun i => hF i j) (c0 n) (hc n).
  have [theta h] := choice hEach.
  by exists theta.
have [theta hTheta] := choice hPick.
pose phi n := @giusti_10_61_assemble_vector_test R m k U hU (theta n).
pose G n x := @giusti_10_61_assemble_gradient R m k (fun i j => d i (theta n j) x).
have hTest n : is_elliptic_system_test U (phi n) := @giusti_10_61_assemble_vector_test_compact R m k U hU (theta n).
have ePhi n j : (fun x => (phi n x-u x) j) = fun x => tv (theta n j) x-u x j.
  by apply: funext=> x; rewrite /phi /giusti_10_61_assemble_vector_test !ffunE.
have eGrad n i j : (fun x => (G n x-F x) (e i) j) = fun x => d i (theta n j) x-F x (e i) j.
  by apply: funext=> x; rewrite hom_addE !ffunE // /G giusti_10_61_assembled_gradientE.
have hVal n j : L (fun x => (phi n x-u x) j).
  rewrite ePhi; exact: (@total_scalar_lp_subtract R E mu hm p%:E _ _ (hTheta n j).1 (hu j).1).
have hGr n i j : L (fun x => (G n x-F x) (e i) j).
  rewrite eGrad; exact: (@total_scalar_lp_subtract R E mu hm p%:E _ _ ((hTheta n j).2.1 i) (hF i j).1).
pose lenV n x := NY (phi n x-u x).
pose lenG n x := NH (G n x-F x).
have hLV n : L (lenV n) := @gt_sobolev_gradient_length_lp R E k mu hm p (ltW hp1) _ (hVal n).
have hGPair n := @mk2_6_11_hilbert_gradient_norm_from_coordinates R m k mu hm p (ltW hp1)
    (fun x => G n x-F x) (fun q : J => hGr n q.1 q.2).
have hLG n := (hGPair n).1.
have hGradBound n := (hGPair n).2.
have hValBound n : N (lenV n) <= \sum_(j < k) N (fun x => (phi n x-u x) j).
  have hZero j : L (fun _ : E => (0:Y) j).
    have e0 : (fun _ : E => (0:Y) j) = fun _ => 0 by apply: funext=> x; rewrite ffunE.
    rewrite e0; exact: (@total_scalar_lp_zero R E mu hm p%:E ltac:(by rewrite lee_fin ltW)).
  have h := @gt_sobolev_gradient_length_difference R E k mu hm p (ltW hp1) (fun x => phi n x-u x) (fun _ => 0)
    (hVal n) hZero.
  have eL : (fun x => NY (phi n x-u x)-NY (0:Y))=lenV n by apply: funext=> x; rewrite /lenV inner_norm0 subr0.
  rewrite eL in h.
  apply: le_trans h _; apply: ler_sum=> j _.
  have eR : (fun x => (phi n x-u x) j-(0:Y) j) = (fun x => (phi n x-u x) j).
    by apply: funext=> x; rewrite [(0:Y) j]ffunE subr0.
  by rewrite eR.
have hNorm : forall f, L f -> 0 <= N f := @function_seminorm_nonnegative R E L N (@finite_total_scalar_lp_norm_laws R E mu hm p%:E).
have hLim (I0 : finType) (f : nat -> E -> R) (g : nat -> I0 -> E -> R) :
    (forall n, L (f n)) -> (forall n, N (f n) <= \sum_(j : I0) N (g n j)) ->
    (forall n j, N (g n j) <= c0 n) -> Lim (fun n => N (f n)).
  move=> hf hB hSmall.
  have hRef := @real_scalar_order_limit R c0 0 #|I0|%:R (@reciprocal_natural_order_limit R).
  rewrite mulr0 in hRef.
  apply: (@real_integral_error_comparison_limit R (fun n => N (f n)) (fun n => #|I0|%:R*c0 n) 0 _ hRef)=> n.
  rewrite subr0 (ger0_norm (hNorm _ (hf n))) mulr_natl -sumr_const.
  apply: le_trans (hB n) _.
  by apply: ler_sum=> j _; exact: hSmall.
have hLV0 : Lim (fun n => N (lenV n)).
  apply: (@hLim [the finType of 'I_k] lenV (fun n j x => (phi n x-u x) j) hLV hValBound)=> n j.
  by rewrite ePhi; exact: ltW (hTheta n j).2.2.1.
have hLG0 : Lim (fun n => N (lenG n)).
  apply: (@hLim J lenG (fun n q x => (G n x-F x) (e q.1) q.2) hLG hGradBound)=> n [i j].
  by rewrite eGrad; exact: ltW ((hTheta n j).2.2.2 i).
have [a [ha ha0]] := @mk2_6_11_quadratic_moments_tend_to_zero R E mu hm p mass hp hMass hVol lenV hLV
  (fun _ _ => inner_norm_nonnegative hY _) hLV0.
have [b [hb hb0]] := @mk2_6_11_quadratic_moments_tend_to_zero R E mu hm p mass hp hMass hVol lenG hLG
  (fun _ _ => inner_norm_nonnegative hH _) hLG0.
exists phi,a,b; split=> //; split.
- move=> n; split; last exact: ha.
  by apply: (@giusti_10_61_euclidean_value_measurable R E k mu hm)=> j; exact: (hVal n j).2.1.
split; last by split.
move=> n.
have hG : M HT (fun x => G n x-F x).
  by apply: (@giusti_10_61_euclidean_gradient_measurable R E m k mu hm)=> [[i j]]; exact: (hGr n i j).2.1.
have hE x : U x -> D (phi n) x=G n x.
  move=> hx.
  rewrite {1}(elliptic_coordinate_hom_expansion (D (phi n) x)) (elliptic_coordinate_hom_expansion (G n x)).
  apply: eq_bigr=> [[i j]] _.
  rewrite /G giusti_10_61_assembled_gradientE.
  rewrite -(@elliptic_test_restricted_gradient R m k U (phi n) (hTest n)).1 //.
  by rewrite (@giusti_10_61_assembled_gradient_entry R m k U hU (theta n) x i j hx).
have hAE := @measure_restrict_almost_everywhere_set R E Leb hLeb U.
split.
- apply: (@measurable_function_almost_equal R E HT mu hm _ _ hG).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x hx.
  by exists (G n x-F x); split=> //; rewrite /= (hE x hx).
apply: (@measure_integral_almost_equal R E mu hm _ _ _ (hb n)).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x hx.
exists ((lenG n x)^+2)%:E.
by rewrite !real_total_integrand_graph /lenG (hE x hx).
Qed.
End DirichletVectorTraceTests.
