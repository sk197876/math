(** Federer (1969), 4.1.28, p. 385:
    choose the next unsigned chart on
    the current residual, retaining the original
    additive rectifiable class. This supporting
    selection lemma is stated for an
    additive subgroup with its original extended
    size. Its recursion proves existence only;
    it introduces no new primitive operator. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import TopologicalGroupUP NonnegativeSum
  NonnegativeGeometricBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [rapid_residual_series_exists]: the
    inductive selection of the actual summands
    in 4.1.28, pp. 385–386. The
    first summand has finite size, while
    the sharp printed dyadic bound applies
    only to later summands, as corrected
    in the published erratum. *)
Theorem rapid_residual_series_exists (R : realType) (V : zmodType)
    (P Good : set V) (M : V -> \bar R) (T : V) :
  is_subgroup (fun x y : V => x+y) (fun x => -x) 0 P ->
  (forall x, (0 <= M x)%E) ->
  (forall x y, P x -> P y -> (M ((x-y)%R) <= M x+M y)%E) ->
  (forall x, P x -> (M x < +oo)%E) ->
  (forall x, Good x -> P x) ->
  (forall S : V, P S -> forall epsilon : R, 0 < epsilon ->
    exists Q : V, Good Q /\ (M ((S-Q)%R) < epsilon%:E)%E) ->
  P T ->
  exists u : nat -> V, exists a : nat -> R,
    (forall k, Good (u k)) /\
    (forall k, P (u k)) /\
    (forall k, 0 <= a k) /\
    (nonnegative_sum setT (fun k => (a k)%:E) < +oo)%E /\
    (forall k, (M (u k) <= (a k)%:E)%E) /\
    (forall k, (M ((T-\sum_(i<k.+1) u i)%R) <
      (((2 : R)^-1)^+(k+3)%N)%:E)%E) /\
    (forall k, (M (u k.+1) < (((2 : R)^-1)^+(k+2)%N)%:E)%E).
Proof.
move=> hP hNonnegative hSubtract hFinite hGood hApprox hT.
pose q : R := 1/2.
have hQ : 0 < q < 1 by rewrite /q; apply/andP; split; lra.
pose e := fun k => q^+(k+3)%N.
have hE k : 0 < e k := exprn_gt0 _ (andP hQ).1.
have hChoice (S : V) k : exists Q : V,
    P S -> Good Q /\ P Q /\ (M ((S-Q)%R) < (e k)%:E)%E.
  have [hS|hS] := pselect (P S).
  - have [Q [hQGood hError]] := hApprox S hS (e k) (hE k).
    exists Q; move=> _; split; first exact: hQGood.
    split; [exact: hGood hQGood|exact: hError].
  - by exists 0; move=> /hS.
have [pick hPick] : exists pick : V -> nat -> V,
    forall S k, P S -> Good (pick S k) /\ P (pick S k) /\
      (M ((S-pick S k)%R) < (e k)%:E)%E.
  have [select hSelect] := choice (fun p : V * nat => hChoice p.1 p.2).
  exists (fun S k => select (S,k))=> S k.
  exact: (hSelect (S,k)).
pose s := fix s (k : nat) : V :=
  match k with 0%N => 0 | j.+1 => s j+pick (T-s j) j end.
pose u := fun k => pick (T-s k) k.
have hStep k : s k.+1 = s k+u k by [].
have hS k : P (s k).
  elim: k => [|k ih]; first exact: subgroup_unit hP.
  rewrite hStep; apply: (subgroup_mul hP ih).
  exact: (hPick _ _ (subgroup_mul hP hT (subgroup_inv hP ih))).2.1.
have hResidual k : P (T-s k).
  exact: (@subgroup_mul V (+%R : V -> V -> V) -%R 0 P hP T (-s k)
    hT (@subgroup_inv V (+%R : V -> V -> V) -%R 0 P hP (s k) (hS k))).
have hData k := hPick _ k (hResidual k).
have hPrefix k : s k = \sum_(i<k) u i.
  elim: k => [|k ih]; first by rewrite big_ord0.
  by rewrite hStep big_ord_recr /= -ih.
have hError k : (M ((T-s k.+1)%R) < (e k)%:E)%E.
  rewrite hStep opprD addrA; exact: (hData k).2.2.
have hLater k : (M (u k.+1) < (q^+(k+2)%N)%:E)%E.
  have hIdentity : (T-s k.+1)-(T-s k.+2) = u k.+1.
    have hResidualStep : T-s k.+2 = (T-s k.+1)-u k.+1.
      by rewrite (hStep k.+1) opprD addrA.
    by rewrite hResidualStep opprB subrKC.
  have hCap := hSubtract (T-s k.+1) (T-s k.+2)
    (hResidual k.+1) (hResidual k.+2).
  rewrite hIdentity in hCap.
  apply: (le_lt_trans (le_trans hCap
    (leeD (ltW (hError k)) (ltW (hError k.+1)))) _).
  rewrite -EFinD lte_fin /e.
  have hPower : 0 < q^+(k+2)%N := exprn_gt0 _ (andP hQ).1.
  have hFirst : q^+(k+3)%N = q^+(k+2)%N*q.
    by rewrite addn3 addn2 exprSr.
  have hSecond : q^+(k.+1+3)%N = q^+(k+2)%N*(q*q).
    by rewrite addn3 addn2 [in LHS]exprSr [in LHS]exprSr mulrA.
  rewrite hFirst hSecond -mulrDr.
  have hScalar : q+q*q < 1 by rewrite /q; lra.
  by rewrite -{2}[q^+(k+2)%N]mulr1 ltr_pM2l.
have hFirstFinite := hFinite (u 0%N) (hData 0%N).2.1.
have hFirstNum : M (u 0%N) \is a fin_num.
  rewrite (ge0_fin_numE (hNonnegative _)); exact: hFirstFinite.
pose c0 := fine (M (u 0%N)).
have hFirstValue : M (u 0%N) = c0%:E by rewrite /c0 fineK.
have hC0 : 0 <= c0.
  have h := hNonnegative (u 0%N); by rewrite hFirstValue lee_fin in h.
pose C := c0+4.
pose a := fun k => C*q^+k.
have hC : 0 <= C by rewrite /C; lra.
have hA k : 0 <= a k := mulr_ge0 hC (exprn_ge0 k (ltW (andP hQ).1)).
have hBound k : (M (u k) <= (a k)%:E)%E.
  case: k => [|k].
  - rewrite hFirstValue /a expr0 mulr1 lee_fin /C; lra.
  - apply: (le_trans (ltW (hLater k))).
    rewrite lee_fin /a addn2 exprSr.
    rewrite [C*q^+k.+1]mulrC.
    apply: ler_wpM2l; first exact: exprn_ge0 _ (ltW (andP hQ).1).
    rewrite /C /q; lra.
exists u,a; split; first by move=> k; exact: (hData k).1.
split; first by move=> k; exact: (hData k).2.1.
split; first exact: hA.
split.
- have hSum := @nonnegative_geometric_bound R C q hC
    (ltW (andP hQ).1) (andP hQ).2.
  exact: le_lt_trans hSum (ltry _).
split; first exact: hBound.
split.
- move=> k; rewrite -hPrefix.
  have h := hError k; by rewrite /e /q div1r in h.
- move=> k; have h := hLater k; by rewrite /q div1r in h.
Qed.
