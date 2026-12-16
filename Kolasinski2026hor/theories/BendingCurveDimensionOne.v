(** MK2, Lemma 3.9. In dimension one a continuous unit velocity
    is constant on the compact parameter interval. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealMetricBackground RealNormUP NormRegularity NormClassOneUP
  EuclideanOneNormDifferential LipschitzUP LipschitzIntervalRetraction
  NormMetricScaleContinuity ContinuousRootFreeSign StieltjesSubstitution.
From Carmo1992 Require Import PiecewiseCurveDistance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BendingCurveDimensionOne.
Variable R : realType.
Local Notation X := R^o.
Local Notation RM := (real_line_metric R).
Local Notation E := (R_n R 1).
Local Notation hP := (@euclidean_inner_productP R 1).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation EM := (inner_metric_space hP).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation B := (@euclidean_inner_product R 1).

(** The single coordinate of the unit velocity cannot change sign.
    Together with the unit length this forces equality of the
    velocities at zero and t, as in the dimension-one case of 3.9. *)
Lemma mk2_bending_one_dimensional_velocity (U : set X) (v : X -> E) (t : R) :
  0 <= t -> (forall z, 0 <= z <= t -> U z /\ N (v z)= 1) ->
  norm_class hNX hN U v 1%N -> v t=v 0.
Proof.
move=> ht hRep hClass.
have hPiece : @carmo_class_one_piece R 1 v 0 t.
  exists U; split; first by move=> z hz; exact: (hRep z hz).1.
  exact ((@norm_class_firstP R X E (fun z : X => `|z|) N hNX hN U v).1 hClass).
have [L [hL [hL0 hLip]]] := carmo_class_one_piece_lipschitz hPiece.
pose V (z : RM) : EM := v (segment_retraction 0 t z).
have hVL := @metric_curve_retraction_lipschitz R [the metricType R of EM] v 0 t L ht (conj hL0 hLip).
pose F (z : RM) : RM := V z ord0.
have hF : continuous F.
  apply: (@metric_fixed_lipschitz_continuous R [the metricType R of RM]
    [the metricType R of RM] F L hL0).
  move=> x y; have h := hVL.2 x y Logic.I Logic.I.
  change (is_true (mdist (V x) (V y) <= L * mdist x y)) in h.
  have hDiff : (V x - V y : E) ord0 = F x - F y by rewrite /F !ffunE.
  rewrite inner_metric_distanceE euclidean_one_norm_coordinate hDiff in h.
  by rewrite real_line_metric_distanceE; exact h.
have hUnit z : 0 <= z <= t -> `|F z|= 1.
  move=> hz; have h := (hRep z hz).2.
  by rewrite /F /V segment_retraction_id // -euclidean_one_norm_coordinate.
have hNo z : 0 <= z -> z <= t -> F z != 0.
  move=> hz0 hzt; have hz : 0 <= z <= t by rewrite hz0 hzt.
  have h := hUnit z hz.
  apply/eqP=> he.
  by move: h; rewrite he normr0=> /eqP; rewrite eq_sym oner_eq0.
have hSign := @continuous_root_free_sign R F 0 t 0 ht hF hNo.
rewrite !subr0 in hSign.
have hT : 0 <= t <= t by rewrite ht lexx.
have h0 : 0 <= (0:R) <= t by rewrite lexx ht.
have hSignUnit (z : RM) (hz : 0 <= z <= t) : Num.sg (F z)=F z.
  have hVal := hUnit z hz.
  case: (leP 0 (F z))=> hz0.
  - have hOne : F z= 1 by rewrite (ger0_norm hz0) in hVal.
    by rewrite hOne sgr1.
  - have hNeg : F z= -1 by rewrite (ltr0_norm hz0) in hVal; rewrite -hVal opprK.
    by rewrite (ltr0_sg hz0) hNeg.
have hCoord : F t=F 0 by rewrite -(hSignUnit t hT) -(hSignUnit 0 h0) hSign.
apply/ffunP=> i; rewrite (ord1 i).
by rewrite /F /V (segment_retraction_id hT) (segment_retraction_id h0) in hCoord.
Qed.
End BendingCurveDimensionOne.
