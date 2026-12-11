(** Federer (1969), 5.2.3, p. 536: finite integrals in the
    weak identity and the shifted coercivity bound pass to
    the common compact-support limit of the smooth tests. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section WeakTestLimits.
Variable R : realType.
Local Notation tends := (fun (f : nat -> R) (c : R) =>
  forall eps : R, 0 < eps -> exists k : nat, forall i, (k <= i)%N -> `|f i-c| < eps).

(** Source for [elliptic_finite_test_affine_limit]: the
    two-term linear expressions in the test limits of
    Federer 5.2.3, p. 536. The multiplier may have either sign. *)
Lemma elliptic_finite_test_affine_limit (f g : nat -> R) (a b c : R) :
  tends f a -> tends g b -> tends (fun i => f i+c * g i) (a+c * b).
Proof.
move=> hf hg eps heps.
have hC : 0 < `|c|+2.
  have := normr_ge0 c; lra.
pose d := eps / (`|c|+2).
have hd : 0<d by rewrite /d divr_gt0.
have [k hk] := hf d hd.
have [l hl] := hg d hd.
exists (maxn k l)=> i hi.
have hF := hk i (leq_trans (leq_maxl k l) hi).
have hG := hl i (leq_trans (leq_maxr k l) hi).
have hSplit : f i+c * g i-(a+c * b) = (f i-a)+c * (g i-b) by ring.
rewrite hSplit.
apply: le_lt_trans (ler_normD _ _) _.
rewrite normrM.
have hBound := ler_wpM2l (normr_ge0 c) (ltW hG).
have hValue : (`|c|+2) * d = eps.
  by rewrite /d mulrC divfK // gt_eqF.
nra.
Qed.

(** Source for [elliptic_finite_test_limit_order]: the
    coercivity inequality remains valid in the class-one
    test limit, as used in Federer 5.2.3, p. 536. *)
Lemma elliptic_finite_test_limit_order (f g : nat -> R) (a b : R) :
  tends f a -> tends g b -> (forall i, f i <= g i) -> a <= b.
Proof.
move=> hf hg hfg; rewrite leNgt; apply/negP=> hab.
pose d := (a-b)/3.
have hd : 0<d by rewrite /d; lra.
have [k hk] := hf d hd.
have [l hl] := hg d hd.
pose i := maxn k l.
have hF := hk i (leq_maxl k l).
have hG := hl i (leq_maxr k l).
move: hF hG; rewrite !ltr_norml=> /andP [hF _] /andP [_ hG].
have hOrder := hfg i.
rewrite /d in hF hG; lra.
Qed.
(** Source for [elliptic_regularized_weak_identity]: the
    actual four tested integrals in Federer 5.2.3, p. 536,
    retain their equality after passing to their finite limits. *)
Lemma elliptic_regularized_weak_identity (b a p q : nat -> R)
    (B A P Q lambda : R) :
  tends b B -> tends a A -> tends p P -> tends q Q ->
  (forall i, b i+lambda * a i = p i+q i) -> B + lambda * A = P+Q.
Proof.
move=> hb ha hp hq hEq.
have hLeft := elliptic_finite_test_affine_limit lambda hb ha.
have hRight : tends (fun i=>p i+q i) (P+Q).
  move=> eps he; have [N hN] := @elliptic_finite_test_affine_limit p q P Q 1 hp hq eps he.
  exists N=> i hi; have h := hN i hi.
  by rewrite !mul1r in h.
have hLe1 i : b i+lambda * a i<=p i+q i by rewrite hEq.
have hLe2 i : p i+q i<=b i+lambda * a i by rewrite hEq.
have hL : B+lambda * A<=P+Q := @elliptic_finite_test_limit_order
  (fun i=>b i+lambda * a i) (fun i=>p i+q i) (B+lambda * A) (P+Q) hLeft hRight hLe1.
have hR : P+Q<=B+lambda * A := @elliptic_finite_test_limit_order
  (fun i=>p i+q i) (fun i=>b i+lambda * a i) (P+Q) (B+lambda * A) hRight hLeft hLe2.
by apply/eqP; rewrite eq_le hL hR.
Qed.

(** Source for [elliptic_regularized_shifted_coercivity]:
    the shifted coercivity passes to the class-one limit in
    Federer 5.2.3, p. 536. *)
Lemma elliptic_regularized_shifted_coercivity (b a s : nat -> R)
    (B A S lambda c : R) :
  tends b B -> tends a A -> tends s S ->
  (forall i, c * s i<=b i+lambda * a i) -> c * S<=B+lambda * A.
Proof.
move=> hb ha hs hIneq.
have hZero : tends (fun _=>0) 0.
  move=> e he; exists 0%N=> i hi; by rewrite subrr normr0.
have hLeft : tends (fun i=>c * s i) (c * S).
  move=> eps he; have [N hN] := @elliptic_finite_test_affine_limit (fun _=>0) s 0 S c hZero hs eps he.
  exists N=> i hi; have h := hN i hi.
  by rewrite !add0r in h.
exact (@elliptic_finite_test_limit_order (fun i=>c * s i) (fun i=>b i+lambda * a i)
  (c * S) (B+lambda * A) hLeft (elliptic_finite_test_affine_limit lambda hb ha) hIneq).
Qed.
End WeakTestLimits.
