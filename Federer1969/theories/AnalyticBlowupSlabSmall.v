(** Federer (1969), 4.3.18, p. 459. Both masses of the
    shrinking time slab tend to zero. At almost every positive
    level both cuts are rectifiable by 4.2.1, p. 395,
    and 4.2.2, p. 398. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentDomain CurrentIntegrationCriterion CurrentBoundary
  CurrentMassSealed CurrentMassRepresentation CurrentSlicesUP CurrentSliceRelations CurrentMeasurableRestriction
  IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP RealMetricBackground
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  LebesgueScalarMeasure ScalarLebesgueBallContext
  AnalyticBlowupSlabMeasure AnalyticBlowupSlabRectifiable AnalyticBlowupSlabDecomposition.
From Federer Require Import Hom.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupSlabSmall.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation UT := (current_domain R n U).
Local Notation C j := (@current_space R h2 n U hU j).
Local Notation M j := (@CurrentMass.value R h2 n j U hU).
Local Notation Rect j := (@is_rectifiable_current R h2 n U hU j).
Local Notation Rep j := (@is_integration_representable_current R h2 n j U hU).
Variable p : X -> R.
Hypothesis hp : continuous (p : XT -> real_line_metric R).
Variable T : C m.+1.
Local Notation Bd := (@current_boundary R h2 n m U hU T).
Variables (hT : Rep m.+1 T) (hB : Rep m Bd).
Hypotheses (hTR : Rect m.+1 T) (hBR : Rect m Bd).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation mu j P hP := (@NormalisedCurrent.measure R h2 n j U hU P hP).
Local Notation cut j P hP Z hZ := (@current_measurable_restriction R h2 n j U hU P hP Z hZ).
Local Notation Pos := (@current_slice_strict_superlevel R n U p 0).
Local Notation Level t := (@current_slice_level R n U p t).
Local Notation Band t := (@current_slice_open_closed_band R n U p 0 t).
Local Notation Plus t := (@current_slice_plus R h2 n m U hU p hp T hT hB t).
Local Notation posit j P hP := (cut j P hP Pos (@current_slice_strict_superlevel_measurable
  R h2 n U hU p hp j P hP 0)).
Local Notation slab j P hP t := (cut j P hP (Band t) (@current_slice_open_closed_band_measurable
  R h2 n U hU p hp j P hP 0 t)).

Local Lemma blowup_slab_measure j (S : C j) (hS : Rep j S) (hSR : Rect j S) δ :
  0<δ -> exists a : R, 0<a /\ forall t, t<=a -> (mu j S hS (Band t) < δ%:E)%E.
Proof.
move=> hd.
have hm := distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n j U hU S hS)).
pose u (x : UT) := p (set_val x).
have hOpen e : measure_measurable (mu j S hS) [set x : UT | setT x /\ 0<u x /\ u x<e].
  change (measure_measurable (mu j S hS)
    (setT `&` (Pos `&` @current_slice_strict_sublevel R n U p e))).
  rewrite setTI.
  exact: (@measure_measurable_intersection R UT _ hm _ _
    (@current_slice_strict_superlevel_measurable R h2 n U hU p hp j S hS 0)
    (@current_slice_strict_sublevel_measurable R h2 n U hU p hp j S hS e)).
have hFin : (mu j S hS [set x : UT | setT x /\ (0<u x)%R /\ (u x<1)%R]< +oo)%E.
  have hLe := @measure_mono R UT (mu j S hS) hm [set x | setT x /\ 0<u x /\ u x<1] setT (subsetT _).
  apply: (le_lt_trans hLe).
  rewrite -(@current_represented_mass_total R h2 n j U hU S hS).
  exact: (rectifiable_current_is_flat_finite_mass hSR).2.
have [a [ha hA]] := @analytic_blowup_closed_slab_measure_small R UT (mu j S hS) hm
  u setT hOpen hFin δ hd.
exists a; split=> // t ht.
have ht' := hA t ht.
have eB : [set x : UT | setT x /\ 0<u x /\ u x<=t] = Band t.
  by apply/seteqP; split=> x; [move=> [_ h]|move=> h; split].
by rewrite eB in ht'.
Qed.

(** Source for [analytic_blowup_small_slabs]: the mass and
    boundary calculation for the compact cut in Federer
    4.3.18, p. 459. *)
Theorem analytic_blowup_small_slabs δ :
  0<δ -> posit m.+1 T hT = T ->
  exists a : R, 0<a /\ measure_almost_everywhere L [set t |
    0<t -> t<a -> mu m.+1 T hT (Level t)=0%E /\ mu m Bd hB (Level t)=0%E /\
      Rect m (slab m Bd hB t) /\ Rect m.+1 (slab m.+1 T hT t) /\
      Plus t + (Bd - posit m Bd hB) =
        @current_boundary R h2 n m U hU (slab m.+1 T hT t)-slab m Bd hB t /\
      (M m (slab m Bd hB t)+M m.+1 (slab m.+1 T hT t) < δ%:E)%E].
Proof.
move=> hd hPos.
have he : 0<δ/2 by rewrite divr_gt0 ?ltr0n.
have [a [ha hA]] := blowup_slab_measure hT hTR he.
have [b [hb hB']] := blowup_slab_measure hB hBR he.
exists (Num.min a b); split; first by rewrite lt_min ha hb.
have [E [hE hNull]] := @current_slice_countable_exceptional_levels R h2 n m U hU p hp T hT hB.
have hAE : measure_almost_everywhere L (~` E) by rewrite /measure_almost_everywhere setCK scalar_lebesgue_countable_null.
apply: (measure_almost_everywhere_mono hL _ hAE)=> t hEt ht ht'.
have [hNt hNb] := hNull t hEt.
split=> //; split=> //.
split; first exact: (@analytic_blowup_slab_rectifiable R h2 n m U hU p hp Bd hB t hBR hNb).
split; first exact: (@analytic_blowup_slab_rectifiable R h2 n m.+1 U hU p hp T hT t hTR hNt).
have [eD [eM eN]] := @analytic_blowup_slab_decomposition R h2 n m U hU p hp T hT hB t ht hPos.
split; first exact eD.
move: ht'; rewrite lt_min=> /andP [h1 h2'].
rewrite eM eN (splitr δ) EFinD.
exact: (lteD (hB' t (ltW h2')) (hA t (ltW h1))).
Qed.
End AnalyticBlowupSlabSmall.
