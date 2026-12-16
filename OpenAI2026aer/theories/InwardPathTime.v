(** OpenAI (2026), Proposition 7.4. A primitive on a closed time interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  NormMetricContinuity NormMetricScaleContinuity TopologicalProductMaps
  RealMetricBackground MetricSubsetBackground CompactMetricSubset
  CompactSupportFunctionUP UniformFunctionNormUP UniformFunctionNorm UniformFunctionNormLaws
  Hom Bilinear NormDifferentialUP NormBoundedLinearTopology.
From Federer Require Import CompleteMetricUP MetricCauchyImages.
From OpenAI2026aer Require Import InwardPath.
From Federer Require Import NormBoundedBilinearUP BoundedBilinearContinuity
  ContinuousOperatorUP NormOperatorNormUP.
From Federer Require Import MetricSubsetCorestriction RealCurveDerivativeUP
  RealCurvePolynomialDerivatives NormHigherCurveDerivativeUP
  NormDifferentialLocal NormDifferentialFiniteSynthesis GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerMetric InnerNorm EuclideanCoordinateTopology
  EuclideanDistributionMeasureContext FiniteCoordinates ScalarNormalizationRegularity
  NormDifferentialScalarProduct NormDifferentialConvexBound NormedPrimitiveCell.
From OpenAI2026aer Require Import ContactInterval ContactPrimitive.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathTime.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation T := (metric_subset (@aer_inward_unit_interval R)).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation J := (@aer_contact_integral R).
Local Notation gett := (fun t : T => (set_val t:R)).
Local Notation clip := (fun x : R => Num.min 1 (Num.max 0 x)).


(** Source for [aer_inward_time_retraction]: blueprint ce:weights.
    Extend the integrand constantly past both endpoints. *)
Lemma aer_inward_time_retraction :
  exists p : line -> T, continuous p /\ forall t, p (gett t) = t.
Proof.
have inside (x : line) : @aer_inward_unit_interval R (clip x).
  rewrite /aer_inward_unit_interval /= in_itv.
  change (is_true (0 <= clip x <= 1)).
  by rewrite le_min ler01 le_max lexx ge_min lexx.
have cont : continuous (fun x : line => (clip x : line)).
  move=> x; apply: (@continuous_min R line (fun _ => 1) (fun y => Num.max 0 y) x).
  - exact: cvg_cst.
  apply: (@continuous_max R line (fun _ => 0) id x); [exact: cvg_cst | exact: cvg_id].
exists (metric_subset_corestriction inside); split.
- exact (@metric_subset_corestriction_continuous R line line _ _ inside cont).
move=> t; apply: val_inj.
change (clip (gett t) = gett t).
have /andP[low up] := aer_inward_time_range t.
by rewrite (max_r low) (min_r up).
Qed.

(** Source for [aer_inward_time_primitive]: blueprint ce:weights.
    Translate the interval by one in order to differentiate
    the integral at the initial time as well. *)
Theorem aer_inward_time_primitive (f : T -> line) :
  continuous f -> exists F : R -> R,
    F 0 = 0 /\ forall t, D F (gett t) (f t).
Proof.
move=> cf.
have [p [cp same]] := aer_inward_time_retraction.
pose g (x : R) := f (p (x-1)).
have cg : continuous (g : line -> line).
  move=> x.
  have shift : {for x, continuous (fun y : line => (y-1 : line))}.
    apply: (@continuousB R R^o line (fun y => y) (fun _ => 1) x);
      [exact: cvg_id | exact: cvg_cst].
  exact (continuous_comp shift (continuous_comp (cp (x-1)) (cf _))).
exists (fun x => J 0 (1+x) g - J 0 1 g); split; first by rewrite addr0 subrr.
move=> t.
have low0 := (andP (aer_inward_time_range t)).1.
have pos : 0 < 1+gett t by lra.
have d := @aer_contact_primitive_derivative R g _ cg pos.
have id : g (1+gett t) = f t by rewrite /g [1+gett t]addrC addrK same.
rewrite id in d.
move=> e ep; have [r [rp low]] := d e ep.
exists r; split=> // h near.
have hs := low h near.
have eqn : J 0 (1+(gett t+h)) g-J 0 1 g-(J 0 (1+gett t) g-J 0 1 g) =
    J 0 (1+gett t+h) g-J 0 (1+gett t) g.
  by rewrite addrA; ring.
by rewrite eqn.
Qed.

Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hA).
Local Notation gx := (inner_norm_real_norm hA).
Local Notation P := (aer_inward_path gx).
Local Notation ev := (@aer_inward_path_at R X NX gx).
Local Notation coef := (@scalar_coefficient_linear_map R X).
Local Notation basis := (@coordinate_basis R m).
Local Notation TX := (real_norm_metric_space gx).

(** Source for [aer_inward_vector_primitive]: blueprint ce:weights.
    Construct the vector primitive by summing the scalar
    primitives in a coordinate basis. *)
Theorem aer_inward_vector_primitive (f : P) :
  exists F : R -> X, F 0 = 0 /\ forall t,
    has_norm_differential abs NX setT F (gett t) (coef (ev f t)).
Proof.
have cont i : continuous (fun t => (ev f t i : line)).
  move=> t; exact (continuous_comp (@aer_inward_path_continuous R X NX gx f t)
    (continuous_comp (@euclidean_distribution_norm_to_inner R m (ev f t))
      (@euclidean_coordinate_continuous R m i (ev f t)))).
have [F hf] := choice (fun i => aer_inward_time_primitive (cont i)).
exists (fun r => \sum_(i < m) F i r *: basis i); split.
- by apply: big1=> i _; rewrite (hf i).1 scale0r.
move=> t.
pose d i := @scalar_coefficient_linear_map R R^o (ev f t i).
have df i := real_curve_derivative_full_differential ((hf i).2 t).
have interior : norm_domain_interior abs setT (gett t) by exists 1; split=> //; exact: ltr01.
have [L [dl vl]] := @norm_differential_finite_synthesis R R^o X abs NX GA gx
  setT (gett t) (Finite.clone 'I_m _) basis F d interior df.
have eqn : L = coef (ev f t).
  apply: hom_ext=> h; rewrite vl.
  change ((\sum_(i < m) (h*ev f t i) *: basis i) = h *: ev f t).
  rewrite -[RHS](congr1 (fun z : X => h *: z) (euclidean_coordinate_expansion (ev f t))).
  by rewrite scaler_sumr; apply: eq_bigr=> i _; rewrite scalerA.
by rewrite -eqn.
Qed.
End InwardPathTime.
