(** OpenAI (2026), Lemma 8.1. The partition and the enlarged cells in the chart. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities InnerNormDifferential
  MetricClosedBalls FiniteSeparatedMetricNetUP EuclideanClosedBallCompact EuclideanUniformBallPacking
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import RadialKernel RadialWeights MeanCutoff
  InwardCollarDepth InwardCutoffProfile InwardWeightEstimate InwardSignedWeight
  InwardProduct InwardMesh InwardCover InwardTent.

From Federer Require Import HilbertFormCompactness NormCoordinateSystemUP
  RealMetricBackground CoveringFamilyUP.
From OpenAI2026aer Require Import BaseDistance InwardChartRadius InwardContinuous
  ChartPullback InwardCellWeights.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope card_scope.
Local Open Scope ring_scope.

Section InwardChartFamily.
Variables (R : realType) (m n : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation depth := (@aer_inward_depth R).
Variables (r h L : R).
Variables (p : nat) (M : R).
Local Notation t := (aer_inward_interior r h).
Local Notation l := (aer_inward_mesh r h L).
Local Notation K := ((4*(L+1))^+m).
Local Notation A := (4+8*K).
Local Notation G := ((p%:R:R)+2*M).
Local Notation D x := (depth r (N x^+2)).
Local Notation w x := (aer_phi p r (N x^+2)).
Variables (k : nat) (z : 'I_k -> X) (f df : R -> R).
Local Notation theta := (@aer_inward_piece R X l k z).
Local Notation bulk := (fun x : X => aer_inward_bulk p r h f (N x^+2)).
Local Notation hit := (fun i x => aer_inward_hit (L* l) (z i) x).
Local Notation J i := (2^+p*w (z i)).
Hypotheses (rp : 0 < r) (hp : 0 < h) (small : 8*h <= 1) (large : 1 <= L)
  (profile : aer_inward_profile f df M)
  (cover : aer_inward_cover r t l L z).
Local Notation cut := (aer_inward_profile_cut profile).
Local Notation centres := (aer_inward_cover_range cover).
Local Notation mesh := (@aer_inward_mesh_size R r h L rp hp small large).
Local Notation cmp := (@aer_inward_cell_weight R m r h L rp hp small large p).
Local Notation room := (@aer_inward_enlargement R m r h L rp hp small large).
Local Notation inn i x := (mdist (z i) x < l).
Local Notation hA := (@euclidean_inner_productP R n).
Local Notation Y := (inner_metric_space hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GV := (inner_norm_real_norm hA).
Variables (S W : set Y) (A0 Q0 : set X) (phi : Y -> X) (psi : X -> Y).
Hypothesis chart : is_norm_coordinate_system GV GN S W A0 phi psi 2%N.
Variables (U : set Y) (s rho : Y -> R) (u : Y -> Y).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A0 psi rho)
  (far : forall y, S y -> ~ W y -> r^+2 <= s y)
  (in0 : forall x, N x < r -> Q0 x)
  (qa : Q0 `<=` A0)
  (pp : (0 < p)%N) (wide : 20 <= L).
Local Notation ob := (@metric_open_ball R X).
Local Notation cb := (@metric_closed_ball R X).
Local Notation cell i := (ob (z i) (4*(5* l))).
Local Notation big0 i := (cb (z i) (4*(5* l))).
Local Notation patch := (psi @` Q0).
Local Notation back := (aer_chart_lift phi psi Q0).
Local Notation chi := (@CharacteristicFunction.value R Y).
Local Notation law := (@CharacteristicFunction.laws R Y).
Local Notation C := (@aer_inward_weight_constant R m L p M).
Local Notation v := (@aer_inward_cell_test R m r h L p M k z f).
Local Notation signed := (@aer_inward_cell_signed R m r h L p M k z f df
  rp hp small large profile cover).
Local Notation part := (@aer_inward_weight_unity R m r h L p M k z f df
  rp hp small large profile cover).
Local Notation poly y := (aer_phi p r (s y)).
Local Notation bulk0 y := (aer_inward_bulk p r h f (s y)).
Local Notation q0 i := (w (z i)).


(** Source for [aer_inward_family_room]: blueprint eq:in:localscalar.
    The closed twentyfold balls used for the scalar estimate
    lie inside the coordinate patch. *)
Lemma aer_inward_family_room :
  5* l <= r /\ forall i, big0 i `<=` Q0 /\
    forall x, big0 i x -> s (psi x) < r^+2.
Proof.
have [/andP[lp _] /andP[lo _] step _] := mesh.
have bound := ler_wpM2r (ltW lp) wide.
have le : h^+2*r <= r/2 by rewrite /aer_inward_interior in lo; lra.
split; first by lra.
move=> i.
have low x (cx : big0 i x) : N x < r.
  apply: (room (centres i)); apply: (le_trans cx); lra.
split; first by move=> x cx; exact (@in0 x (low x cx)).
move=> x cx.
have ax := @qa _ (@in0 x (low x cx)).
rewrite (aer_inward_chart_square chart dist normal ax).
have high := low x cx.
by have := inner_norm_nonnegative hB x; rewrite !expr2; nra.
Qed.

(** Source for [aer_inward_family_region]: blueprint in:collar.
    Restrict the partition identity to the two nonzero sets
    on which it is needed. *)
Lemma aer_inward_family_region y :
  S y -> s y <= (r/2)^+2 \/ 0 < bulk0 y ->
  patch y /\ (N (phi y) <= t \/ 0 < bulk (phi y)).
Proof.
move=> sy active.
have near : s y < r^+2.
  case: active=> [le|pos].
  - by apply: (le_lt_trans le); rewrite !expr2; move: rp; nra.
  rewrite ltNge; apply/negP=> hi.
  by rewrite /aer_inward_bulk /aer_inward_thin (aer_phi_outside pp rp hi)
    mulr0 subrr ltxx in pos.
have [wy eqn _] := aer_inward_base_inside chart dist normal far sy near.
have nx : N (phi y) < r.
  rewrite eqn expr2 [r^+2]expr2 in near; move: rp; nra.
split; first by exists (phi y); [exact (@in0 _ nx)|exact (norm_coordinate_base_inverse chart sy wy)].
rewrite eqn in active.
case: active=> [le|pos]; last by right.
have [_ /andP[lo _] _ _] := mesh.
left; apply: (le_trans _ lo).
by rewrite !expr2 in le; move: rp; nra.
Qed.

(** Source for [aer_inward_family_unity]: blueprint eq:in:bulkvariation. *)
Lemma aer_inward_family_unity y :
  S y -> s y <= (r/2)^+2 \/ 0 < bulk0 y -> \sum_i back (theta i) y = 1.
Proof.
move=> sy active.
have [py where0] := aer_inward_family_region sy active.
under eq_bigr do rewrite (aer_chart_lift_on _ _ py).
exact (part where0).
Qed.

(** Source for [aer_inward_family_signed_sum]: blueprint eq:in:bulksigned.
    Restore the factor at each centre before summation. *)
Theorem aer_inward_family_signed_sum (a : R) y :
  S y -> \sum_i a*C*q0 i*back (v i) y = a*bulk0 y.
Proof.
move=> sy.
have eqn i : a*C*q0 i*back (v i) y = back (theta i) y*(a*bulk0 y).
  case: (pselect (patch y))=> py; last by rewrite !(aer_chart_lift_off _ _ py) mulr0 mul0r.
  rewrite !(aer_chart_lift_on _ _ py).
  move: py=> [x qx <-]; have ax := @qa _ qx.
  rewrite (norm_coordinate_cancel chart ax) (aer_inward_chart_square chart dist normal ax).
  have eq0 := (signed i).2 x.
  have group : a*C*q0 i*v i x = a*(C*q0 i*v i x) by ring.
  by rewrite group eq0; ring.
under eq_bigr do rewrite eqn.
rewrite -mulr_suml.
case: (eqVneq (bulk0 y) 0)=> [->|nz]; first by rewrite !mulr0.
have sn := aer_inward_base_nonnegative dist far sy.
have nn := (andP (@aer_inward_split_bounds R p r h f (aer_mean_range cut) _ sn).2).1.
have high : 0 < bulk0 y by rewrite lt_neqAle eq_sym nz nn.
by rewrite (aer_inward_family_unity sy (or_intror high)) mul1r.
Qed.

(** Source for [aer_inward_family_cover_sum]: blueprint eq:in:bulkvariation.
    On each enlarged ball replace the value at the centre
    by a multiple of the value at the point. The overlap
    estimate counts just these balls. *)
Theorem aer_inward_family_cover_sum y :
  S y -> \sum_i q0 i*chi (psi @` cell i) y <= K*2^+p*poly y.
Proof.
move=> sy.
have nn := (andP (aer_phi_bounds p r (aer_inward_base_nonnegative dist far sy))).1.
have wn := mulr_ge0 (exprn_ge0 p (ler0n R 2)) nn.
have [/andP[lp _] _ _ _] := mesh.
have low i : q0 i*chi (psi @` cell i) y <= hit i (phi y)*(2^+p*poly y).
  case: (pselect ((psi @` cell i) y))=> iy; last first.
    rewrite (characteristic_off_set (law _) iy) mulr0.
    by apply: (mulr_ge0 _ wn); rewrite /aer_inward_hit; case: ifP=> _; lra.
  rewrite (characteristic_on_set (law _) iy) mulr1.
  move: iy=> [x cx <-].
  have close : mdist (z i) x <= L* l.
    apply: (le_trans (ltW cx)).
    by have := ler_wpM2r (ltW lp) wide; lra.
  have nx := room (centres i) close.
  have ax := @qa _ (@in0 x nx).
  rewrite (norm_coordinate_cancel chart ax) /aer_inward_hit close mul1r.
  rewrite (aer_inward_chart_square chart dist normal ax).
  by have [_ _ le _] := cmp (centres i) close.
apply: (le_trans (y := \sum_i hit i (phi y)*(2^+p*poly y))).
  by apply: ler_sum=> i _; exact (low i).
by rewrite -mulr_suml -mulrA; exact (ler_wpM2r wn (aer_inward_cover_count cover _)).
Qed.
End InwardChartFamily.
