(** Giusti (2003), section 10.2, equation (10.21). Apply the
    energy estimate to each successive tangential derivative on
    a smaller concentric half-cube. The unused larger cube in the
    first comparison provides the margin for the first tangential step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP CurrentMapDifferential
  EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP ExtendedRealOrderLimit VectorDaniellHypotheses.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryHalfCube BoundarySquareRestriction BoundaryWeakDerivativeRestriction
  BoundaryCaccioppoliIteration.
From Giusti2003 Require Import BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration
  BoundaryTangentialCaccioppoliStep.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialCaccioppoliIteration.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation half := [set x : E | 0 < x ord0].
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation full := (@giusti_10_20_full_cube R n).
Local Notation I rho f a := (is_measure_integral rho (real_total_integrand f) a%:E).
Local Notation SQ j F b := (I (measure_restrict Leb (Q j)) (fun x => (NH (F x))^+2) b).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation e := (@coordinate_basis R m).
Local Notation W j s := (has_weak_derivative (@giusti_10_7_half_cube_interior R n j) (gt_one_coordinate_multiindex s)).
Variables (A : S_m H R^o 2) (c B a : R).
Hypotheses (hc : 0 < c) (hB : 0 < B) (ha : 0 < a) (ha1 : a < 1)
  (hAB : (symmetric_operator_norm GH.1 NS A <= B%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w))
  (hSep : is_separable_normed_space GH).
Local Notation rad r j := (a^+j*r).
Local Notation trace_data r j v F := (@giusti_10_5_homogeneous_trace_data R n k A (fun l => full (rad r l)) j v F).

Theorem giusti_10_21_concentric_tangential_gradient_energy_uniform :
  exists C, 0 <= C /\ forall r : R, 0 < r ->
  forall (u : seq 'I_n -> X -> Y) (F : seq 'I_n -> X -> H) b0,
    (forall w, trace_data r (size w) (u w) (F w)) ->
    (forall w s l, W (rad r (size w).+1) (lift ord0 s) (fun x => u w x l) (fun x => u (s::w) x l)) ->
    (forall w i l, W (rad r (size w)) i (fun x => u w x l) (fun x => F w x (e i) l)) ->
    SQ r (F [::]) b0 ->
    forall w, exists b, SQ (rad r (size w).+1) (F w) b /\
      b <= (@giusti_10_21_caccioppoli_constant R a C (size w)/(rad r 1%N)^+(2*size w))*b0.
Proof.
have [C [hC hStep]] := @giusti_10_21_tangential_gradient_energy_step R n k A c B hc hB hAB hRank hSep a ha ha1.
exists C; split=> // r hr u F b0 hTrace hPartial hGrad hb0.
have hRad j : 0 < rad r j by rewrite mulr_gt0 ?exprn_gt0.
have eRad j : rad r j.+1=rad r j*a by rewrite exprS; ring.
have hRadMono j : rad r j.+1 <= rad r j.
  rewrite eRad -{2}[(rad r j)]mulr1 (ler_pM2l (hRad j)).
  exact: ltW ha1.
have hQHalf t : Q t `<=` half.
  by move=> x hx; have /andP[hl _] := hx ord0; rewrite eqxx in hl.
have hQMeas t := @giusti_10_20_half_cube_measurable R n t.
have hMom w j : is_measure_measurable_function (measure_restrict Leb (Q (rad r j))) (partial_function_total (F w : E -> HT)) /\
    exists b, SQ (rad r j) (F w) b.
  have [_ [theta [p [q [p_j [q_j [_ [[hF hQ] _]]]]]]]] := hTrace w.
  have [hMeas [b [hb _]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb half (Q (rad r j))
    (@hQHalf (rad r j)) (hQMeas _) (F w) q hF hQ.
  by split=> //; exists b.
pose cst := @giusti_10_21_caccioppoli_constant R a C.
elim=> [|s w ih].
- have hF0 := (hMom [::] 0%N).1.
  have er : rad r 0%N = r by rewrite expr0 mul1r.
  rewrite er in hF0.
  have hQSub := @giusti_10_7_half_cube_nested R n (rad r 1%N) r ltac:(by rewrite -{2}er; exact: hRadMono 0%N).
  have [_ [b [hb hLe]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb (Q r) (Q (rad r 1%N))
    hQSub (hQMeas _) (F [::]) b0 hF0 hb0.
  exists b; split; first exact hb.
  by rewrite /= divr1 mul1r.
have [b [hb hBnd]] := ih.
pose j := size w.
pose t := rad r j.+1.
have hCrow : 0 < t := hRad _.
have h := hTrace (s::w).
destruct h as (hEq & theta & p & q & p_j & q_j & hu & hF & hTheta & hp_j & hq_j & hp & hq).
have eQ := @giusti_10_20_full_cube_half R n t hCrow.
have hEqQ (phi : X -> Y) : is_elliptic_system_test (Q t) phi ->
    I (measure_restrict Leb half) (fun x => elliptic_form_value A (F (s::w) x) (D phi x)) 0.
  rewrite -eQ; exact: hEq.
have hWeakF l : W t (lift ord0 s) (fun x => u w x l) (fun x => F w x (e (lift ord0 s)) l).
  exact: (@giusti_10_3_weak_derivative_restrict R m (Q t) (Q (rad r j))
     (@giusti_10_7_half_cube_interior R n t) (@giusti_10_7_half_cube_interior R n (rad r j))
     (@giusti_10_7_half_cube_nested R n t (rad r j) (hRadMono j)) 1%N
     (gt_one_coordinate_multiindex (lift ord0 s)) _ _ (@hGrad w (lift ord0 s) l)).
have [d [hd hLe]] := @hStep t hCrow (u w) (u (s::w)) (F w) (F (s::w)) s theta p q b p_j q_j
  hEqQ (@hPartial w s) hWeakF hb hTheta hu hF hp_j hq_j hp hq.
exists d; split.
- change (SQ (rad r j.+2) (F (s::w)) d).
  by rewrite eRad; exact hd.
change (d <= (cst j.+1/(rad r 1%N)^+(2*j.+1))*b0).
apply: le_trans hLe _.
apply: le_trans (@ler_wpM2l R (C/t^+2) (divr_ge0 hC (sqr_ge0 t)) _ _ hBnd) _.
have et : t = a^+j*rad r 1%N.
  rewrite /t !exprS expr0; ring.
have eC : (C/t^+2)*((cst j/(rad r 1%N)^+(2*j))*b0) = (cst j.+1/(rad r 1%N)^+(2*j.+1))*b0.
  rewrite et /cst /= exprMn invfM mulnS exprD !invfM.
  ring.
by rewrite eC.
Qed.
Variable r : R.
Hypothesis hr : 0 < r.
Variables (u : seq 'I_n -> X -> Y) (F : seq 'I_n -> X -> H).

Theorem giusti_10_21_concentric_tangential_gradient_energy b0 :
  (forall w, trace_data r (size w) (u w) (F w)) ->
  (forall w s l, W (rad r (size w).+1) (lift ord0 s) (fun x => u w x l) (fun x => u (s::w) x l)) ->
  (forall w i l, W (rad r (size w)) i (fun x => u w x l) (fun x => F w x (e i) l)) ->
  SQ r (F [::]) b0 ->
  exists C, 0 <= C /\ forall w, exists b, SQ (rad r (size w).+1) (F w) b /\
    b <= (@giusti_10_21_caccioppoli_constant R a C (size w)/(rad r 1%N)^+(2*size w))*b0.
Proof.
move=> hTrace hPartial hGrad hb0.
have [C [hC h]] := giusti_10_21_concentric_tangential_gradient_energy_uniform.
by exists C; split=> //; exact: (@h r hr u F b0 hTrace hPartial hGrad hb0).
Qed.
End BoundaryTangentialCaccioppoliIteration.
