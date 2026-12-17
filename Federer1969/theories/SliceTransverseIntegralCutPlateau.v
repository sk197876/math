(** Federer (1969), 4.3.11, p. 449. To compare a band
    restriction with the weighted density formula, use
    a smooth plateau supported in its strict interior.
    The compact cutoff is that of 4.1.1, pp. 344–345. *)
From mathcomp Require Import all_boot all_order all_algebra ssrint
  boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormRegularity NormBoundedLinearTopology
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  FiniteCoordinates LinearBasis CompactSupportFunctionUP SmoothCompactSet SmoothCompactCutoffUP
  SmoothCompactCutoffExistence RealMetricBackground CovariantMeasureOpenMeasurability VitaliNonmeasurableSet
  SliceTransverseIntegralCutIntervals.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BandPlateau.
Variable R : realType.
Variable N : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation LR := (real_line_metric R).
Local Notation sp := (@real_function_support R XT).
Variables (F : set XT) (alpha : X -> R).
Hypotheses (hF : @compact XT F) (hAlpha : continuous (fun x : XT => (alpha x : LR)))
  (hInteger : forall x, F x -> @real_integers R (alpha x)).
Variable j : int.
Local Notation c := (j%:~R : R).
Variables a b : R.
Hypotheses (ha0 : c-1/2<a) (ha : a<c) (hb : c<b) (hb0 : b<c+1/2).
Local Notation Z := [set x : XT | a<alpha x /\ alpha x<b].
Local Notation Fc := (F `&` [set x | alpha x=c]).

(** Source for [slice_transverse_band_plateau]: use the
    compact cutoff of Federer 4.1.1, pp. 344–345, on
    the integer fibre portion of 4.3.11, p. 449. *)
Theorem slice_transverse_band_plateau :
  exists (theta : X -> R) (W : set XT),
    norm_class_all_orders hNX (@scalar_absolute_value_norm R) (fun _=>True) theta /\
    @compact XT (sp theta) /\ sp theta `<=` Z /\
    @open XT W /\ F `<=` W /\
    forall x, W x -> theta x=(if (a<alpha x) && (alpha x<=b) then 1 else 0).
Proof.
have hClosed : @closed XT [set x | alpha x=c].
  exact: (@continuous_closedP XT LR (fun x=>alpha x)).1 hAlpha [set (c:LR)]
    (compact_closed (@metric_hausdorff R LR) (@compact_set1 LR c)).
have hFc : @compact XT Fc := compact_closedI hF hClosed.
have hZ : @open XT Z.
  exact: openI (@real_strict_upper_level_open R XT alpha a hAlpha)
    (@real_strict_lower_level_open R XT alpha b hAlpha).
have hFZ : Fc `<=` Z by move=> x [_ hx]; split; rewrite hx.
have hZi x : Z x -> norm_domain_interior NX Z x.
  move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX Z x).2.
  exact: (open_nbhs_nbhs (conj hZ hx)).
pose K := @Build_smooth_compact_set R X NX hNX Z Fc hFZ hFc.
have [theta hT] := @smooth_compact_cutoff_exists R X NX hNX N (@coordinate_basis R N)
  (@coordinate_basisP R N) Z K hZi.
have [O [hO [hFO hOne]]] := smooth_cutoff_neighbourhood_plateau hT.
pose W := (O `&` Z) `|` [set x : XT | alpha x<a] `|` [set x : XT | b<alpha x].
have hW : @open XT W.
  exact: openU (openU (openI hO hZ) (@real_strict_lower_level_open R XT alpha a hAlpha))
    (@real_strict_upper_level_open R XT alpha b hAlpha).
exists theta,W; split; first exact: smooth_cutoff_class hT.
split; first exact: smooth_cutoff_compact hT.
split; first exact: smooth_cutoff_support_in_domain hT.
split=> //; split.
- move=> x hx.
  case: (pselect (alpha x=c))=> e.
    left; left; split.
    + exact: (@hFO x (conj hx e)).
    exact: (@hFZ x (conj hx e)).
  have [k eK] := @hInteger x hx.
  case: (ltP (alpha x) a)=> hA; first by left; right.
  case: (ltP b (alpha x))=> hB; first by right.
  have hAk : a <= (k%:~R : R) by rewrite -eK.
  have hBk : (k%:~R : R) <= b by rewrite -eK.
  have eJK := (@slice_transverse_integer_band_at R j k a b ha0 ha hb hb0).1
    (conj hAk hBk).
  by exfalso; apply: e; rewrite eK -eJK.
move=> x [[[hx hxZ]|hx]|hx].
- by rewrite (hOne x hx) hxZ.1 (ltW hxZ.2).
- have hOff : ~sp theta x.
    move=> h; have hZx := smooth_cutoff_support_in_domain hT h.
    by move: (lt_trans hx hZx.1); rewrite ltxx.
  by rewrite (real_function_zero_off_support hOff) ltNge (ltW hx).
have hOff : ~sp theta x.
  move=> h; have hZx := smooth_cutoff_support_in_domain hT h.
  by move: (lt_trans hx hZx.2); rewrite ltxx.
by rewrite (real_function_zero_off_support hOff) leNgt hx andbF.
Qed.
End BandPlateau.
