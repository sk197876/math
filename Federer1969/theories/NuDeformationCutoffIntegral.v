(** Federer (1969), 4.2.26, pp. 427 and 431. Finite
    strict superlevel cuts of integral approximants at
    the common regular levels are integral currents. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentMassSealed
  CurrentSupportGeometry NormalCurrentsUP NormalCurrentBoundary
  CompactRepresentedCurrentMass
  RealMetricBackground
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  AdmissibleDeformationRectifiableRestriction IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentMonotone
  IntegralClosureStatements IntegralClosureBall IntegralClosureUnconditional
  BoundaryRectifiabilityLocalReplacement
  AdmissibleDeformationUP AdmissibleDeformationSuperlevel
  AdmissibleDeformationRectifiableIndex
  LebesgueScalarMeasure MeasureAlmostUP MeasureAlmostBasic
  CurrentSlicesUP CurrentMeasurableRestriction CurrentIntegrationCriterion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationCutoffIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation bd m := (@current_boundary R h2 n m Full hFull).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation normal m := (@is_normal_current R h2 n Full hFull m).
Local Notation intIn m K := (@is_integral_current_supported_in R h2 n Full
  hFull m K).
Local Notation rectIn m K := (@is_rectifiable_current_supported_in R h2 n m
  Full hFull K).
Local Notation rect m := (@is_rectifiable_current R h2 n Full hFull m).

(** Source for [nu_deformation_normal_rectifiable_interior]:
    the two ordinary conditions give integrality on a ball
    by 4.2.16(2), p. 413, and then on a compact neighbourhood
    of the true support by 4.1.24, p. 380. This is used on the
    finite cuts in the proof of 4.2.26, p. 431. *)
Lemma nu_deformation_normal_rectifiable_interior m (T : C m) (J : Index) :
  normal m T -> rect m T ->
  (forall x, spt m T x -> Int (car J) x) -> intIn m J T.
Proof.
move=> hN hR hJ.
have hJR := @rectifiable_current_interior_index R h2 n Full hFull m J T hR hJ.
case: m T hN hR hJ hJR=> [|j] T hN hR hJ hJR //.
have [K hK] := hR.
have [c [hc [hKB _]]] := @integral_closure_common_ball R n K K.
have hRetr := @integral_closure_ball_retract R n 0 c hc.
have hKR := @rectifiable_current_compact_monotone R h2 n Full hFull K _
  hKB j.+1 T hK.
have hBN := @normal_current_boundary R h2 n Full hFull j T hN.
have hBFin := @compact_represented_current_finite_mass R h2 n j Full hFull
  (bd j T) hBN.1.1 hBN.2.
have hI := ((@federer_4_2_16_2_unconditional R h2 n j) _ hRetr T).1
  (conj hKR hBFin).
split; first exact hJR.
apply: (@rectifiable_current_interior_index R h2 n Full hFull j J).
  by exists (@closed_ball_index R n 0 c); exact hI.2.
move=> x hx; apply: hJ.
exact: (@current_boundary_support_subset R h2 n j Full hFull T x hx).
Qed.

Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation uc := (@admissible_weight_continuous R n u hu).
Local Notation repr m := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation L1 := (@lebesgue_scalar_measure R).

(** Source for [nu_deformation_superlevel_cut]: the original
    strict superlevel restriction from Federer 4.2.2, p. 397,
    used for the finite cuts of 4.2.26, p. 431. *)
Definition nu_deformation_superlevel_cut m (T : C m) (hT : repr m T) r :=
  @current_measurable_restriction R h2 n m Full hFull T hT
    (@current_slice_strict_superlevel R n Full u r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull
      u uc m T hT r).

(** Source for [nu_deformation_superlevel_cut_rectifiable]:
    the strict superlevel cut in 4.2.2, p. 397 is an open
    restriction, so the claim follows by 4.1.28, p. 385. *)
Lemma nu_deformation_superlevel_cut_rectifiable m (T : C m) (hT : repr m T) r :
  rect m T -> rect m (nu_deformation_superlevel_cut hT r).
Proof.
have hO : @open XT [set x | r < u x].
  exact: ((@continuousP XT (real_line_metric R) _).1 uc _ (@open_gt R r)).
exact: (@rectifiable_current_open_restriction R h2 n Full hFull m T hT
  [set x | r < u x] hO _).
Qed.

(** Source for [nu_deformation_superlevel_cuts_normal]:
    apply the almost-everywhere assertion of 4.2.1, p. 396,
    to each integral approximant in 4.2.26, p. 427. *)
Lemma nu_deformation_superlevel_cuts_normal m (T : nat -> C m)
    (hN : forall i, normal m (T i)) :
  measure_almost_everywhere L1
    [set r | forall i, normal m (nu_deformation_superlevel_cut (hN i).1.1 r)].
Proof.
have hL := lebesgue_scalar_is_measure R.
have hA i := @admissible_superlevel_normal_ae R h2 n u hu m (T i) (hN i).
pose P i := [set r | normal m (nu_deformation_superlevel_cut (hN i).1.1 r)].
have hAll := @measure_almost_everywhere_countable R
  (real_line_metric R) nat L1 hL setT P (countableP _)
    (fun i _ => hA i).
apply: (measure_almost_everywhere_mono hL _ hAll) => r hr i.
exact: hr i Logic.I.
Qed.
End NuDeformationCutoffIntegral.
