(** OpenAI (2026), Proposition 4.3. The terminal
    generation and the cost at a preceding generation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationDepth.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).

(** Source for [aer_separation_depth]: blueprint
    eq:ct:recursion-parameters. Take the next strictly larger
    integer. At an integral argument this adds one generation. *)
Definition aer_separation_depth (N t : R) :=
  (Num.truncn (10*N*L t)).+1.
Local Notation j := aer_separation_depth.

(** Source for [aer_separation_depth_bounds]: blueprint
    eq:ct:recursion-parameters and eq:ct:motion-budget. *)
Lemma aer_separation_depth_bounds N t :
  0 <= N -> 1 <= t -> 10*N*L t < (j N t)%:R <= 10*N*L t+1.
Proof.
move=> np t1.
have tp := lt_le_trans ltr01 t1.
have lp : 0 <= L t by rewrite -real_logarithm_one real_logarithm_order // ltr01.
have pos : 0 <= 10*N*L t by nra.
have /andP[lo hi] := truncn_itv pos.
by rewrite /j hi /= -natr1 lerD2r.
Qed.

(** Source for [aer_separation_discount]: blueprint ct:separated,
    last display. Use the tangent inequality at one half for
    the lower bound on the logarithm of two. *)
Lemma aer_separation_discount (N t : R) :
  0 <= N -> 1 <= t -> ((2:R)^+(j N t))^-1 <= pow t (-N).
Proof.
move=> np t1.
have tp := lt_le_trans ltr01 t1.
have lp : 0 <= L t by rewrite -real_logarithm_one real_logarithm_order // ltr01.
have two : 0 < (2:R) by lra.
have lower : 1/2 <= L 2.
  have h := real_logarithm_tangent (ltac:(by rewrite invr_gt0) : 0 < (2:R)^-1).
  rewrite (real_logarithm_inverse two) in h.
  have half : (2:R)^-1 = 1/2 by rewrite mul1r.
  by rewrite half in h; lra.
have hi := (andP (aer_separation_depth_bounds np t1)).1.
have d := ler_wpM2l (ler0n R (j N t)) lower.
have u := mulr_ge0 np lp.
rewrite -[2](real_exponential_logarithm laws two)
  -real_exponential_natural_multiple -real_exponential_negative_inverse
  (real_power_positive_base _ tp) real_exponential_order mulNr lerN2.
by lra.
Qed.

(** Source for [aer_node_cost]: blueprint eq:ct:node-conclusion.
    Index the bound by the number of generations still available.
    The terminal cost is enlarged by twice the fixed margin. *)
Definition aer_node_cost (C K e : R) (i : nat) :=
  2*C*e + ((2:R)^+i)^-1*K.

(** Source for [aer_node_terminal]: blueprint eq:ct:node-conclusion.
    At the last generation domination by the variation suffices. *)
Lemma aer_node_terminal (C K e : R) :
  0 <= C -> 0 <= e -> K <= aer_node_cost C K e 0.
Proof. by move=> cp ep; rewrite /aer_node_cost expr0 invr1 mul1r; nra. Qed.

(** Source for [aer_node_successor]: blueprint eq:ct:node-conclusion.
    One step incurs the margin and half of the preceding bound. *)
Lemma aer_node_successor C K e i :
  aer_node_cost C K e i.+1 = C*e + aer_node_cost C K e i/2.
Proof.
rewrite /aer_node_cost exprS invfM.
set u := ((2:R)^+i)^-1; by field.
Qed.

(** Source for [aer_node_positive]: blueprint eq:ct:node-conclusion.
    The bound is nonnegative also for a node of zero mass. *)
Lemma aer_node_positive C K e i :
  0 <= C -> 0 <= K -> 0 <= e -> 0 <= aer_node_cost C K e i.
Proof.
move=> cp kp ep; rewrite /aer_node_cost.
have p : 0 <= ((2:R)^+i)^-1 by rewrite invr_ge0 exprn_ge0 ?ler0n.
by nra.
Qed.

(** Source for [aer_node_step]: blueprint eq:ct:node-conclusion,
    eq:ct:bad-total and eq:ct:good-total. Here v denotes the
    mass of the periodic background, B the budget of the node,
    and I the signed integral before the margin is subtracted. *)
Lemma aer_node_step C K e i (B v I : R) :
  1 <= C -> 0 <= K -> 0 <= e -> 0 <= B -> v <= (C-1)*B ->
  (0 < I-e*v -> I-e*v <= aer_node_cost C K e i*B/2 + e*B/8) ->
  I <= aer_node_cost C K e i.+1*B.
Proof.
move=> c1 kp ep bp hv high.
have err := ler_wpM2l ep hv.
have pos := mulr_ge0 (aer_node_positive i (le_trans ler01 c1) kp ep) bp.
have eb := mulr_ge0 ep bp.
rewrite aer_node_successor.
case: (ltP 0 (I-e*v))=> test; last by nra.
by have := high test; nra.
Qed.

(** Source for [aer_node_root]: blueprint eq:ct:separated-estimate,
    last paragraph of the proof. Increasing N by one absorbs
    the fixed constants and the factor two in the root budget. *)
Theorem aer_node_root (C K N P t d B I : R) :
  0 <= C -> 0 <= K -> 0 <= P -> P+1 <= N -> 1 <= t ->
  2*(2*C+K) <= t -> 0 <= d -> 0 <= B -> B <= 2*d ->
  I <= aer_node_cost C K (pow t (-N)) (j N t)*B ->
  I <= pow t (-P)*d.
Proof.
move=> cp kp pp pn t1 size dp bp bd est.
have np : 0 <= N by lra.
have tp := lt_le_trans ltr01 t1.
have ep : 0 <= pow t (-N) by exact: real_power_nonnegative.
have lp : 0 <= L t by rewrite -real_logarithm_one real_logarithm_order // ltr01.
have first : t * pow t (-N) <= pow t (-P).
  rewrite !(real_power_positive_base _ tp)
    -[t in t*_](real_exponential_logarithm laws tp)
    -(real_exponential_add laws) real_exponential_order.
  by nra.
have small := ler_wpM2r kp (aer_separation_discount np t1).
have bound : 2*aer_node_cost C K (pow t (-N)) (j N t) <= pow t (-P).
  apply: le_trans _ first.
  by rewrite /aer_node_cost; have := ler_wpM2r ep size; nra.
apply: le_trans est _.
have pos := aer_node_positive (j N t) cp kp ep.
apply: le_trans (ler_wpM2l pos bd) _.
by rewrite mulrA [aer_node_cost _ _ _ _ * 2]mulrC; exact (ler_wpM2r dp bound).
Qed.
End SeparationDepth.
