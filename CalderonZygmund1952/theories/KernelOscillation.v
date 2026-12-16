(** Calderón–Zygmund (1952), Chapter I. Oscillation of a
    regularised translation kernel. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import Hom RealNormUP HilbertFormCompactness
  NormDifferentialUP NormDifferentialConvexBound NormConvexHullDiameter.
From CalderonZygmund1952 Require Import BadEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section KernelOscillation.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R => `|x|).
Variables (h C : R) (k : V -> R).

(** Source for [cz_kernel_derivative]: blueprint lem:cancel,
    before eq:cancel:segment. The smoothing scale h controls
    the differential at the origin. *)
Definition cz_kernel_derivative :=
  forall p : V, exists L : Hom V R^o,
    @has_norm_differential R V R^o N abs (fun _ => True) k p L /\
    forall v, `|L v|*(h+N p)^+m.+1 <= C*N v.

Hypotheses (hp : 0 < h) (cn : 0 <= C) (dk : cz_kernel_derivative).

(** Source for [cz_segment_radius]: blueprint eq:cancel:segment.
    Along the segment use the larger of h and the distance
    from the origin. The constant six covers both alternatives. *)
Lemma cz_segment_radius (b p : V) (s : R) :
  h <= s -> N (p-b) <= 5*s ->
  (s = h \/ 16*s < N b) -> s + N b <= 6*(h+N p).
Proof.
move=> hs near alt.
have tri := inner_norm_triangle hB p (b-p).
rewrite addrC subrK -[b-p]opprB inner_normN in tri.
have pn := inner_norm_nonnegative hB p.
case: alt=> [eq|far]; move: near tri pn hp hs; lra.
Qed.

(** Source for [cz_segment_differential]: blueprint
    eq:cancel:segment to eq:cancel:difference. *)
Lemma cz_segment_differential (b p : V) (s : R) :
  h <= s -> N (p-b) <= 5*s -> (s = h \/ 16*s < N b) ->
  exists L : Hom V R^o,
    @has_norm_differential R V R^o N abs (fun _ => True) k p L /\
    forall v, `|L v| <= (6^+m.+1*C/(s+N b)^+m.+1)*N v.
Proof.
move=> hs near alt; have [L [ld lb]] := dk p.
exists L; split=> // v.
have sp := lt_le_trans hp hs.
have pos : 0 < s+N b by apply: (lt_le_trans sp); rewrite lerDl inner_norm_nonnegative.
have scale := cz_segment_radius hs near alt.
have comp := lerXn2r m.+1 (ltW pos) (le_trans (ltW pos) scale) scale.
rewrite mulrAC ler_pdivlMr ?exprn_gt0 //.
apply: (le_trans (ler_wpM2l (normr_ge0 _) comp)).
rewrite exprMn mulrCA -mulrA.
exact (ler_wpM2l (exprn_ge0 _ (ler0n R 6)) (lb v)).
Qed.

(** Source for [cz_kernel_difference]: blueprint
    eq:cancel:difference. Use the mean value inequality of
    Federer 3.1.1 on the closed ball containing the segment. *)
Theorem cz_kernel_difference :
  cz_kernel_oscillation h (fun x y => k (x-y)) (6^+m.+1*C*5).
Proof.
move=> x z y s hs inside alt.
pose b : V := x-z.
have dist : mdist z x = N b by rewrite metric_sym inner_metric_distanceE.
rewrite dist in alt *.
have sp := lt_le_trans hp hs.
have pos : 0 < s+N b by apply: (lt_le_trans sp); rewrite lerDl inner_norm_nonnegative.
pose M := 6^+m.+1*C/(s+N b)^+m.+1.
have mn : 0 <= M by rewrite /M divr_ge0 ?mulr_ge0 ?exprn_ge0 ?ler0n ?cn ?ltW.
have diff : N (x-y-b) <= 5*s.
  rewrite /b opprB [z-x]addrC addrACA subrr add0r addrC.
  by move: inside; rewrite /metric_closed_ball /= inner_metric_distanceE.
have zero : N (b-b) <= 5*s by rewrite subrr inner_norm0 mulr_ge0 ?ler0n ?ltW.
have lip := @norm_differential_convex_bound R V R^o N abs hN
  (scalar_absolute_value_norm R) (fun _ => True) [set p | N (p-b) <= 5*s]
  k M (@norm_ball_inner_convex R V N hN b (5*s)) mn
  (fun p near => cz_segment_differential hs near alt)
  (x-y) b diff zero.
have inc := le_trans lip (ler_wpM2l mn diff).
apply: (le_trans (ler_wpM2r (ltW (exprn_gt0 m.+1 pos)) inc)).
by rewrite /M mulrAC divfK ?(gt_eqF (exprn_gt0 _ pos)) // mulrA.
Qed.
End KernelOscillation.
