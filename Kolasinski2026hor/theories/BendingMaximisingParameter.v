(** MK2, Theorem 3.12. Choose the last parameter maximizing
    the distance to the ball centre. At an interior maximum the
    centre direction is orthogonal to the actual curve velocity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology normedtype lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP
  RealMetricBackground MetricPairDistance LipschitzUP LipschitzBasic LipschitzIntervalRetraction
  StieltjesSubstitution IntervalBumpFunctions CompactMaximum NormMetricScaleContinuity
  NormDifferentialUP NormDifferentialLinear NormDifferentialSubtraction
  NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra NormDifferentialLocalMaximum
  NormHigherCurveDerivativeUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BendingMaximum.
Variables (R : realType) (n : nat).
Local Notation X := R^o.
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation B := (@euclidean_inner_product R n).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).
Local Notation Lip := (@is_metric_lipschitz R [the metricType R of RM] [the metricType R of EM]).

(** The compact set of maximisers in the first paragraph of
    the proof of 3.12 contains its greatest parameter. *)
Lemma mk2_bending_last_distance_maximum (F : RM -> EM) (v : EM) (r : R) :
  0 <= r -> Lip `[0,r] F ->
  exists b : R, 0 <= b <= r /\
    (forall z, 0 <= z <= r -> N (F z-v) <= N (F b-v)) /\
    (forall z, 0 <= z <= r -> N (F z-v)=N (F b-v) -> z<=b).
Proof.
move=> hr [L [_ [hL hLip]]].
pose FF (z : RM) : EM := F (segment_retraction 0 r z).
have hFF := @metric_curve_retraction_lipschitz R [the metricType R of EM] F
  0 r L hr (conj hL hLip).
pose q (z : RM) : RM := mdist (FF z) v.
have hq : continuous q.
  apply: (@metric_fixed_lipschitz_continuous R [the metricType R of RM]
    [the metricType R of RM] q L hL).
  move=> z w; rewrite real_line_metric_distanceE /q.
  have h := metric_pair_distance_change_bound (FF z) v (FF w) v.
  rewrite mdistxx addr0 in h.
  exact: le_trans h (hFF.2 z w Logic.I Logic.I).
have hId : continuous (fun z : RM => (z : R^o)) by move=> z; exact: cvg_id.
have hNative : continuous (fun z : RM => (q z : R^o)).
  by move=> z; exact: continuous_comp (hq z) (hId (q z)).
pose K : set RM := `[0,r].
have hK : compact K := @segment_compact R 0 r.
have hNonempty : K !=set0 by exists (0:RM); change (0 <= (0:R) <= r); rewrite lexx.
have [s [hs hMax]] := @continuous_compact_maximum R RM K (fun z => (q z : R^o)) hNonempty hK hNative.
pose C := K `&` [set z | q z = q s].
have hClosed : closed [set z : RM | q z = q s].
  apply: (@preimage_closed RM R^o (fun z => (q z : R^o)) [set q s]); last exact: closed_eq.
  by move=> z _; exact: hNative z.
have hCompact : compact C := compact_closedI hK hClosed.
have hC : C !=set0 by exists s; split.
have [b [[hb hEq] hLast]] := @continuous_compact_maximum R RM C
  (fun z => (z : R^o)) hC hCompact hId.
have hqE (z : RM) : 0 <= z <= r -> q z = N (F z-v).
  by move=> hz; rewrite /q /FF (segment_retraction_id hz) inner_metric_distanceE.
exists b; split; first exact hb.
split.
- move=> z hz; rewrite -(hqE z hz) -(hqE b hb) hEq.
  exact: hMax z hz.
- move=> z hz hValue; apply: hLast; split; first exact hz.
  change (q z=q s).
  by rewrite (hqE z hz) -hEq (hqE b hb).
Qed.

(** The derivative of the squared distance vanishes at the
    interior parameter selected in the proof of 3.12. *)
Lemma mk2_bending_interior_maximum_orthogonal (U : set X) (F : X -> E) (v u : E) (b r : R) :
  0 < b -> b < r ->
  (forall z, 0 <= z <= r -> N (F z-v) <= N (F b-v)) ->
  has_norm_differential NX N U F b (scalar_coefficient_linear_map u) ->
  B u (v-F b)=0.
Proof.
move=> hb0 hbr hMax hD.
pose D := @scalar_coefficient_linear_map R E u.
pose G (x : X) := F x-v.
have hConst := @norm_differential_constant R X E NX N hNX hN U b v
  (norm_differential_interior hD).
have hG : has_norm_differential NX N U G b D.
  have h := @norm_differential_subtract R X E NX N hNX hN U F (fun _=>v) b D 0 hD hConst.
  by rewrite subr0 in h.
pose Q (x : X) : X := B (G x) (G x).
pose L := @norm_bilinear_product_linear_term R X E E X B (inner_bilinear hP) (G b) (G b) D D.
have hBound (x y : E) : NX (B x y) <= 1 * (N x*N y).
  by rewrite mul1r; exact: inner_cauchy hP x y.
have hQ : has_norm_differential NX NX U Q b L :=
  @norm_differential_bilinear_product R X E E X NX N N NX hNX hN hN hNX B
    (inner_bilinear hP) 1 U G G b D D ler01 hBound hG hG.
have hLocal : exists e : R, 0 < e /\ forall h, NX h < e -> Q (b+h) <= Q b.
  exists (Num.min b (r-b)); split; first by rewrite lt_min hb0 subr_gt0.
  move=> h; rewrite lt_min=> /andP [h0 h1].
  have hxUp := ler_norm h.
  have hxDown : -h <= `|h| by have hNeg := ler_norm (-h); by rewrite normrN in hNeg.
  have hz : 0 <= b+h <= r by apply/andP; split; lra.
  rewrite /Q -!(inner_norm_sqr hP) (ler_sqr (inner_norm_nonnegative hP _) (inner_norm_nonnegative hP _)).
  exact: hMax (b+h) hz.
have hZero := @norm_differential_local_maximum_zero R X NX hNX U Q b L hQ hLocal 1.
change (B (1*:u) (F b-v)+B (F b-v) (1*:u)=0) in hZero.
rewrite !scale1r (inner_symmetric hP (F b-v) u) in hZero.
have hOr : B u (F b-v)=0 by lra.
by rewrite -opprB -[(- (F b-v))%R]scaleN1r (bilZr (inner_bilinear hP)) hOr scaler0.
Qed.
End BendingMaximum.
