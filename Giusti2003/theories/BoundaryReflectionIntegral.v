(** Giusti (2003), Lemma 3.4, pp. 95–96. Integration of an
    evenly reflected scalar density gives twice its integral over
    the positive half. This gives the norm factor for the values
    and for the absolute values of the reflected derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanCoordinateHyperplaneNull
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  TotalScalarCutoff SummableRealFunctionUP SummableRealArithmetic RestrictedTotalLone
  AdmissibleDeformationRectifiableRestriction.
From Giusti2003 Require Import BoundaryOrthogonalPatchIntegral BoundaryRoundPatchMeasure BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryReflectionGeometry.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionIntegral.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_3_4_flat_reflection R n).
Local Notation fold := (@giusti_3_4_flat_fold R n).
Variable B : set E.
Hypotheses (hB : measure_measurable Leb B) (hInvariant : forall x, B (Q x) <-> B x).
Local Notation U := (B `&` [set x : E | 0 < x ord0]).
Local Notation V := (B `&` [set x : E | x ord0 < 0]).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).

Theorem giusti_3_4_signed_reflection_integral (f : E -> R) (b s : R) :
  I (mu U) f b ->
  I (mu B) (fun x : E => (if x ord0 < 0 then s else 1)*f (fold x)) (b+s*b).
Proof.
move=> hF.
have e : (Q : E -> E) @` U = V.
  apply/seteqP; split=> x.
  - move=> [y [hy hy0] <-]; split; first exact: (hInvariant y).2 hy.
    by rewrite /= giusti_3_4_flat_reflection_coordinate eqxx oppr_lt0.
  move=> [hx hx0]; exists (Q x); last exact: giusti_3_4_flat_reflectionK.
  split; first exact: (hInvariant x).2 hx.
  by rewrite /= giusti_3_4_flat_reflection_coordinate eqxx oppr_gt0.
have hPlane : measure_measurable Leb [set x : E | 0 < x ord0].
  have h := @giusti_10_3_half_space_measurable R n.
  exact: h.
have hUM : measure_measurable Leb U := @measure_measurable_intersection R E Leb hLeb _ _ hB hPlane.
have hVM : measure_measurable Leb V.
  rewrite -e; exact: (@giusti_10_3_orthogonal_patch_image R m Q (@giusti_3_4_flat_reflection_orthogonal R n) U hUM).
have eInv : (fun x : E => f (Q (Q x))) = f by apply: funext=> x; rewrite giusti_3_4_flat_reflectionK.
have hFV : I (mu V) (fun x => f (Q x)) b.
  have hPull : I (mu U) (fun x => f (Q (Q x))) b by rewrite eInv.
  have h := (@giusti_10_3_orthogonal_patch_integral R m Q (@giusti_3_4_flat_reflection_orthogonal R n)
    U (fun x => f (Q x)) b%:E).1 hPull.
  exact (eq_rect _ (fun S : set E => I (mu S) (fun x => f (Q x)) b) h V e).
have hCut W g a (hM : measure_measurable Leb W) :
    I (mu W) g a -> I Leb (total_scalar_cutoff W g) a.
  move=> hI.
  exact ((@restricted_real_integral_cutoff_iff R E Leb hLeb W g a%:E hM).1 hI).
have hFV' : I (mu V) (fun x => s*f (Q x)) (s*b) :=
  @real_total_integral_scale R E (mu V) (hm V) _ b s hFV.
have hSum := @real_total_integral_add R E Leb hLeb _ _ b (s*b) (@hCut U f b hUM hF)
  (@hCut V (fun x => s*f (Q x)) (s*b) hVM hFV').
have hOn : measure_almost_everywhere Leb [set x : E | x ord0 <> 0].
  rewrite /measure_almost_everywhere.
  apply: (@measure_null_subset R E Leb hLeb _ [set x : E | x ord0=0] _
    (@euclidean_coordinate_hyperplane_null R m ord0 0)).
  by move=> x hx; exact: (contrapT hx).
apply: (@restricted_real_integral_cutoff_iff R E Leb hLeb B _ (b+s*b)%:E hB).2.
apply: (@measure_integral_almost_equal R E Leb hLeb _ _ _ hSum).
apply: (@measure_almost_everywhere_mono R E Leb hLeb _ _ _ hOn)=> x hx.
exists ((total_scalar_cutoff B (fun y : E => (if y ord0 < 0 then s else 1)*f (fold y)) x)%:E).
rewrite !real_total_integrand_graph; split; last by [].
congr (_%:E).
case: (pselect (B x))=> hX.
- case: (ltP (x ord0) 0)=> hd.
  + have hv : V x := conj hX hd.
    have hnU : ~ U x.
      move=> [_ h]; change (is_true (0 < x ord0)) in h.
      by move: (lt_trans h hd); rewrite ltxx.
    by rewrite total_scalar_cutoff_off // total_scalar_cutoff_on // total_scalar_cutoff_on //
      /giusti_3_4_flat_fold hd add0r.
  have hd0 : 0 < x ord0.
    case: (eqVneq (x ord0) 0)=> [he|hN]; first by exfalso; exact: hx he.
    by rewrite lt_neqAle eq_sym hN.
  have hu : U x := conj hX hd0.
  have hnV : ~ V x.
    move=> [_ h]; change (is_true (x ord0 < 0)) in h.
    by move: (le_lt_trans hd h); rewrite ltxx.
  by rewrite total_scalar_cutoff_on // total_scalar_cutoff_off // total_scalar_cutoff_on //
    /giusti_3_4_flat_fold (le_gtF hd) addr0 mul1r.
have hnu : ~ U x by move=> [h _].
have hnv : ~ V x by move=> [h _].
by rewrite !total_scalar_cutoff_off // add0r.
Qed.

Corollary giusti_3_4_even_reflection_integral (f : E -> R) b :
  I (mu U) f b -> I (mu B) (fun x => f (fold x)) (2*b).
Proof.
move=> hb.
have h := @giusti_3_4_signed_reflection_integral f b 1 hb.
have e : (fun x : E => (if x ord0 < 0 then (1:R) else 1)*f (fold x)) =
    (fun x : E => f (fold x)).
  by apply: funext=> x; case: (x ord0 < 0); rewrite mul1r.
rewrite e mul1r in h.
have -> : 2*b = b+b by ring.
exact: h.
Qed.
End BoundaryReflectionIntegral.
