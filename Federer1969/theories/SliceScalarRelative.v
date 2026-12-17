(** Federer (1969), 4.3.4, pp. 440–441: the two one-sided
    slices on the original open domain of a locally Lipschitz
    scalar function. The restrictions agree with those of a
    global extension agreeing near the current support. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormMetricScaleContinuity NormDifferentialUP NormClassZeroTopology OpenLocalLipschitzCompact
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentRestrictionAlmostSets NormalisedCurrentSealed CurrentRadonSupport
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  LipschitzUP CurrentSlicesUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  TopologicalBorel SliceScalarTrapezoidMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceScalarRelative.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation p := (@euclidean_one_project R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation bd := (@current_boundary R h2 n m U hU).
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Local Notation w := (fun x : X => p (f x)).
Local Notation wp := (fun x : UT => w (set_val x)).
Local Notation AS r := (@current_slice_strict_superlevel R n U w r).
Local Notation AI r := (@current_slice_strict_sublevel R n U w r).
Local Notation lev r := (@current_slice_level R n U w r).

(** Source for [slice_scalar_relative_continuous]: continuity of the
    scalar map on its actual open domain in 4.3.4, p. 440. *)
Lemma slice_scalar_relative_continuous : continuous (wp : UT -> real_line_metric R).
Proof.
have hp : continuous (p : YT -> real_line_metric R).
  apply: (@metric_fixed_lipschitz_continuous R YT (real_line_metric R) p 1 ler01).
  by move=> y z; rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r
    slice_scalar_line_distance.
have hF := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U f hU hf.
have hUcont := @norm_class_zero_restriction_continuous R X Y NX NY hNX hNY U f hF.
pose mapped := fun x : UT => (f (set_val x) : YT).
change (continuous ((p : YT -> real_line_metric R) \o mapped)).
by move=> x; apply: continuous_comp; [exact: hUcont x|exact: hp (mapped x)].
Qed.

Local Notation mu d P hP := (@NormalisedCurrent.measure R h2 n d U hU P hP).
Local Notation rep d P hP :=
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n d U hU P hP)).
Local Notation res d P hP A hA := (@current_measurable_restriction R h2 n d U hU P hP A hA).

(** Source for [slice_scalar_relative_superlevel_measurable]: the
    strict superlevel restriction from 4.2.1, p. 395, for the locally
    Lipschitz scalar map of 4.3.4. *)
Lemma slice_scalar_relative_superlevel_measurable d (P : C d)
    (hP : @is_integration_representable_current R h2 n d U hU P) r :
  measure_measurable (mu d P hP) (AS r).
Proof.
apply: current_slice_borel_set_measurable; apply: open_borel_set.
change (open (wp @^-1` [set t : real_line_metric R | r<t])).
exact: ((@continuousP UT (real_line_metric R) _).1 slice_scalar_relative_continuous _
  (@open_gt R r)).
Qed.

(** Source for [slice_scalar_relative_sublevel_measurable]: the
    strict sublevel restriction from 4.2.1, p. 395, for the locally
    Lipschitz scalar map of 4.3.4. *)
Lemma slice_scalar_relative_sublevel_measurable d (P : C d)
    (hP : @is_integration_representable_current R h2 n d U hU P) r :
  measure_measurable (mu d P hP) (AI r).
Proof.
apply: current_slice_borel_set_measurable; apply: open_borel_set.
change (open (wp @^-1` [set t : real_line_metric R | t<r])).
exact: ((@continuousP UT (real_line_metric R) _).1 slice_scalar_relative_continuous _
  (@open_lt R r)).
Qed.

Variable T : C m.+1.
Hypothesis hT : @is_integration_representable_current R h2 n m.+1 U hU T.
Hypothesis hB : @is_integration_representable_current R h2 n m U hU (bd T).

(** Source for [slice_scalar_relative_plus]: the first right-slice
    formula of 4.2.1, p. 395, as used in 4.3.4, p. 440. *)
Definition slice_scalar_relative_plus r : C m :=
  res m (bd T) hB (AS r) (slice_scalar_relative_superlevel_measurable hB r) -
  bd (res m.+1 T hT (AS r) (slice_scalar_relative_superlevel_measurable hT r)).

(** Source for [slice_scalar_relative_minus]: the first left-slice
    formula of 4.2.1, p. 395, as used in 4.3.4, p. 440. *)
Definition slice_scalar_relative_minus r : C m :=
  bd (res m.+1 T hT (AI r) (slice_scalar_relative_sublevel_measurable hT r)) -
  res m (bd T) hB (AI r) (slice_scalar_relative_sublevel_measurable hB r).

Variable g : X -> R.
Hypothesis hg : continuous (g : XT -> real_line_metric R).
Hypothesis hAg : forall x, @current_support R h2 n U hU m.+1 T x -> g x = w x.

(** Source for [slice_scalar_relative_loci_agree]: replacing the map
    by a Lipschitz extension near the support in 4.3.4, p. 441,
    changes the thresholds only on a variation-null set, by the
    support and variation definitions in 4.1.1, p. 345, and
    4.1.5, p. 349. *)
Local Lemma slice_scalar_relative_loci_agree d (P : C d)
    (hP : @is_integration_representable_current R h2 n d U hU P)
    (hSP : @current_support R h2 n U hU d P `<=` @current_support R h2 n U hU m.+1 T)
    (A : set R) :
  measure_almost_everywhere (mu d P hP)
    [set x : UT | A (g (set_val x)) <-> A (w (set_val x))].
Proof.
have hmu := distribution_representation_measure (rep d P hP).
have hCarried : measure_almost_everywhere (mu d P hP)
    [set x : UT | @current_support R h2 n U hU d P (set_val x)].
  exact: (@current_radon_outside_support_null R h2 n d U hU P hP).
apply: (measure_almost_everywhere_mono hmu _ hCarried)=> x hx.
change (A (g (set_val x)) <-> A (w (set_val x))).
by rewrite (@hAg _ (@hSP _ hx)).
Qed.

(** Source for [slice_scalar_relative_plus_equality]: invariance of the
    right-slice formula in 4.3.4, p. 441, under the extension from
    the current support. *)
Lemma slice_scalar_relative_plus_equality r :
  @current_slice_plus R h2 n m U hU g hg T hT hB r = slice_scalar_relative_plus r.
Proof.
have hEqT := @slice_scalar_relative_loci_agree m.+1 T hT (fun _ hx => hx)
  [set s | r<s].
have hEqB := @slice_scalar_relative_loci_agree m (bd T) hB
  (@current_boundary_support_subset R h2 n m U hU T) [set s | r<s].
have hRT := @current_measurable_restriction_almost_sets R h2 n m.+1 U hU T hT
  (@current_slice_strict_superlevel R n U g r) (AS r)
  (@current_slice_strict_superlevel_measurable R h2 n U hU g hg m.+1 T hT r)
  (slice_scalar_relative_superlevel_measurable hT r) hEqT.
have hRB := @current_measurable_restriction_almost_sets R h2 n m U hU (bd T) hB
  (@current_slice_strict_superlevel R n U g r) (AS r)
  (@current_slice_strict_superlevel_measurable R h2 n U hU g hg m (bd T) hB r)
  (slice_scalar_relative_superlevel_measurable hB r) hEqB.
by rewrite /current_slice_plus /slice_scalar_relative_plus hRT hRB.
Qed.

(** Source for [slice_scalar_relative_minus_equality]: invariance of the
    left-slice formula in 4.3.4, p. 441, under the extension from
    the current support. *)
Lemma slice_scalar_relative_minus_equality r :
  @current_slice_minus R h2 n m U hU g hg T hT hB r = slice_scalar_relative_minus r.
Proof.
have hEqT := @slice_scalar_relative_loci_agree m.+1 T hT (fun _ hx => hx)
  [set s | s<r].
have hEqB := @slice_scalar_relative_loci_agree m (bd T) hB
  (@current_boundary_support_subset R h2 n m U hU T) [set s | s<r].
have hRT := @current_measurable_restriction_almost_sets R h2 n m.+1 U hU T hT
  (@current_slice_strict_sublevel R n U g r) (AI r)
  (@current_slice_strict_sublevel_measurable R h2 n U hU g hg m.+1 T hT r)
  (slice_scalar_relative_sublevel_measurable hT r) hEqT.
have hRB := @current_measurable_restriction_almost_sets R h2 n m U hU (bd T) hB
  (@current_slice_strict_sublevel R n U g r) (AI r)
  (@current_slice_strict_sublevel_measurable R h2 n U hU g hg m (bd T) hB r)
  (slice_scalar_relative_sublevel_measurable hB r) hEqB.
by rewrite /current_slice_minus /slice_scalar_relative_minus hRT hRB.
Qed.

(** Source for [slice_scalar_relative_null_level]: the zero-atom
    hypothesis of 4.3.4, p. 441, is preserved on extending the map
    from the support of the current. *)
Lemma slice_scalar_relative_null_level d (P : C d)
    (hP : @is_integration_representable_current R h2 n d U hU P)
    (hSP : @current_support R h2 n U hU d P `<=` @current_support R h2 n U hU m.+1 T) r :
  mu d P hP (lev r) = 0%E -> mu d P hP (@current_slice_level R n U g r) = 0%E.
Proof.
move=> h0; have hm := distribution_representation_measure (rep d P hP).
pose Out := [set x : UT | ~ @current_support R h2 n U hU d P (set_val x)].
have hOut : mu d P hP Out = 0%E := @current_radon_outside_support_null R h2 n d U hU P hP.
apply: (measure_null_subset hm _ (measure_null_union hm h0 hOut))=> x hx.
case: (pselect (@current_support R h2 n U hU d P (set_val x)))=> hS.
  left.
  change (w (set_val x) = r).
  have hx' : g (set_val x) = r := hx.
  exact: (eq_trans (esym (@hAg _ (@hSP _ hS))) hx').
by right.
Qed.
End SliceScalarRelative.
