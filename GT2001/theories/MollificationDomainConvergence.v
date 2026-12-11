(** Gilbarg and Trudinger (2001), Lemma 7.2, p. 149.
    The whole-space result applied to the zero extension gives
    convergence of the actual regularisation on the domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions
  SmoothingKernelUP SmoothingDilationUP SmoothingConvolutionUP
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpAlmostEquality TotalScalarLpFiniteSeminorm
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureLpAlmostEquality
  AdmissibleDeformationRectifiableRestriction
  MeasureSubsetIntegral RealSubsetIntegralGraph SummableRealFunctionUP
  ScalarVectorIntegralIdentification TotalScalarCutoff.
From GT2001 Require Import MollificationLpConvergence MollificationLpRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DomainConvergence.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Variables (phi : X -> R) (psi : R -> X -> R).
Hypotheses (hPhi : is_smoothing_kernel phi) (hPsi : is_smoothing_dilation phi psi).
Variable p : R.
Hypothesis hp : 1 < p.
Variable U : set T.
Hypothesis hU : measure_measurable Leb U.
Local Notation nu := (measure_restrict Leb U).
Local Notation hn := (measure_restrict_is_measure hm U).
Local Notation N := (finite_total_scalar_lp_norm nu p%:E).

Theorem gt_7_2_domain_mollification_lp_converges (f : X -> R) :
  total_scalar_lp nu p%:E f ->
  exists g : R -> X -> R,
  (forall h, 0 < h -> forall x, is_measure_subset_integral Leb U
    (real_total_integrand (fun y : T => f y*psi h (x-y))) (g h x)%:E) /\
  forall epsilon, 0 < epsilon -> exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
  total_scalar_lp nu p%:E (g h) /\ N (fun x => g h x-f x) < epsilon.
Proof.
move=> hf.
pose F := total_scalar_cutoff U f.
have hF := (@gt_7_2_zero_extension_lp_isometry R T Leb hm p (ltW hp) U hU f hf).1.
have [g hg] := @gt_7_13_smoothing_family_lp R n phi psi hPhi hPsi p hp F hF.
exists g; split.
- move=> h hh x.
  have hi := @scalar_vector_integral_identification R T Leb _ _ ((hg h hh).1 x).
  apply: (@real_subset_integral_total R T Leb U
    (fun y : T => f y*psi h (x-y)) (fun y : T => psi h (x-y)*F y)
    (g h x)%:E _ _).2 hi.
  + by move=> y hy; rewrite /F total_scalar_cutoff_on // mulrC.
  by move=> y hy; rewrite /F total_scalar_cutoff_off // mulr0.
move=> epsilon he.
have [delta [hd hNear]] := @gt_7_2_mollification_lp_converges R n phi psi hPhi hPsi p hp
  F g hF (fun h hh => (hg h hh).1) epsilon he.
exists delta; split=> // h hh hSmall.
have hG := (hNear h hh hSmall).1.
have [hGL _] := @gt_7_2_restriction_lp_bound R T Leb hm p (ltW hp) U hU (g h) hG.
split=> //.
pose e x := g h x-F x.
pose d x := g h x-f x.
have heL := @total_scalar_lp_subtract R T Leb hm p%:E (g h) F hG hF.
have [heD hBound] := @gt_7_2_restriction_lp_bound R T Leb hm p (ltW hp) U hU e heL.
have hdL := @total_scalar_lp_subtract R T nu hn p%:E (g h) f hGL hf.
have hEq : measure_almost_everywhere nu [set x : T | e x=d x].
  apply: (@measure_almost_everywhere_mono R T nu hn _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hm U))=> x hx.
  change (g h x-F x=g h x-f x).
  by rewrite /F (total_scalar_cutoff_on f hx).
rewrite /finite_total_scalar_lp_norm -(@total_scalar_lp_norm_almost_equal R T nu hn p%:E
  e d heD hdL hEq).
exact: le_lt_trans hBound (hNear h hh hSmall).2.
Qed.
End DomainConvergence.
