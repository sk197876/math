(** OpenAI (2026), Lemma 6.2. Return from the period to the physical chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricSubsetBackground
  CompactMetricSubset CompactMetricFiniteRadon SubtypeCompactHausdorff
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureScaleIntegral SummableRealFunctionUP
  MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  MeasurePushforward ProperMapUP RadonProperPushforward
  RadonWeightedPushforwardIntegral OpenSubspaceMeasure
  SubspaceBorelRegularMeasure RestrictedIntegralIdentity
  PartialZeroExtension MeasureIntegralGraphEquivalence
  FunctionLatticeUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import ContactProbability ContactRadon.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerNormedTopology NormMetricScaleContinuity.
From OpenAI2026aer Require Import ContactCell ContactRoom ContactWeight
  ContactTrace.

From Federer Require Import CoveringFamilyUP EuclideanHausdorffLebesgue
  EuclideanLebesgueDimensions HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP TopologicalBorel BorelFunctionUP BorelFunctionBasic BorelFamilyBasic.
From OpenAI2026aer Require Import ContactPlacement BaseDilation InwardSignedWeight
  SeparationDilation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section FluxPlacement.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation V := [the metricType R of Y].
Local Notation cb := (@metric_closed_ball R V).
Local Notation ob := (@metric_open_ball R V).
Local Notation measure := (set Y -> \bar R).
Local Notation period := (16*1:R).
Local Notation mid := (@aer_contact_midpoint R m period).
Local Notation cell := (@aer_contact_cube R m period).
Local Notation Z := [the metricType R of (@metric_subset R V cell)].
Local Notation inc := (fun z : Z => (val z : Y)).
Local Notation shift := (@aer_contact_displacement R m 0 1).
Variables (y : Y) (l : R).
Local Notation unit := (@aer_base_inverse R T y l).
Local Notation back := (@aer_base_dilation R T y l).
Local Notation price := ((l^+m)^-1).
Local Notation place := (@aer_contact_placed_measure R m 0 1 price).
Local Notation push := (fun nu : measure => measure_pushforward (unit : Y -> Y) nu).

(** Source for [aer_flux_translate]: blueprint eq:pk:cube-range.
    Put the centre of the physical chart at the midpoint
    of the fundamental cube after dilation. *)
Definition aer_flux_translate (z : Y) : Y := unit z + shift.

(** Source for [aer_flux_return]: blueprint eq:pk:cube-range. *)
Definition aer_flux_return (z : Y) : Y := back (z-shift).

(** Source for [aer_flux_placed]: blueprint eq:pk:all-contact-bound.
    This is the ambient representative of the measure
    used in the periodic Gaussian averages. *)
Definition aer_flux_placed (nu : measure) :=
  measure_pushforward inc (place (push nu)).

Hypothesis lp : 0 < l.
Local Notation F := aer_flux_translate.
Local Notation G := aer_flux_return.

(** Source for [aer_flux_translateK]: blueprint eq:st:scaling. *)
Lemma aer_flux_translateK : cancel F G.
Proof. by move=> z; rewrite /F /G addrK (aer_base_inverseK y lp). Qed.

(** Source for [aer_flux_returnK]: blueprint eq:st:scaling. *)
Lemma aer_flux_returnK : cancel G F.
Proof. by move=> z; rewrite /F /G (aer_base_dilationK y lp) subrK. Qed.

(** Source for [aer_flux_centre]: blueprint eq:st:scaling. *)
Lemma aer_flux_centre : G mid = y.
Proof.
by rewrite /G /aer_contact_displacement subr0 subrr /aer_base_dilation scaler0 add0r.
Qed.

(** Source for [aer_flux_return_distance]: blueprint eq:st:scaling. *)
Lemma aer_flux_return_distance z w :
    mdist (G z) (G w) = l* mdist z w.
Proof.
by rewrite /G (aer_inward_scaled_distance y lp) aer_contact_shift_distance.
Qed.

(** Source for [aer_flux_translate_distance]: blueprint eq:st:scaling. *)
Lemma aer_flux_translate_distance z w :
    mdist (F z) (F w) = l^-1* mdist z w.
Proof.
by rewrite /F aer_contact_shift_distance (aer_separation_inverse_distance y lp).
Qed.

(** Source for [aer_flux_placed_value]: blueprint eq:pk:cube-range.
    Sets contained in the fourfold enlargement are
    tested without further restriction. *)
Lemma aer_flux_placed_value (nu : measure) (H : set Y) :
    H `<=` cb mid (4*1) ->
    aer_flux_placed nu H = (price%:E * nu (G @` H))%E.
Proof.
move=> sub.
rewrite /aer_flux_placed (@aer_contact_placed_image R m 0 1 price ltr01 _)
  /measure_scale /measure_pushforward /measure_restrict.
congr (_ * nu _)%E; apply/seteqP; split.
- move=> z [_ mem]; exists (F z)=> //.
  exact (aer_flux_translateK z).
move=> _ [z hz <-]; split.
- rewrite /G (aer_base_dilationK y lp).
  have near := sub _ hz.
  rewrite /metric_closed_ball /= in near *.
  by rewrite -(@aer_contact_shift_distance R m 0 (z-shift) shift)
    subrK aer_contact_displacement_centre.
by change (H (F (G z))); rewrite aer_flux_returnK.
Qed.
End FluxPlacement.
