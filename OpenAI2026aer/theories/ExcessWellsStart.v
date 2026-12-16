(** OpenAI (2026), Section 5.4. The enlarged list at the threshold. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric Hom MetricSubsetBackground.
From OpenAI2026aer Require Import NormalList ListMatching.

From Federer Require Import RealExponentialUP RealExponentialSealed FlatExponentialPowerBound RealExponentialLaws.
From OpenAI2026aer Require Import SeparationGroups ExcessWells ExcessWellBody
  ExcessAdjusted ExcessRoughPrice ExcessMomentRate.
From Federer Require Import RealPower.
From OpenAI2026aer Require Import ExcessListDistance ExcessRough.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessWellsStart.
Variables (R : realType) (k q : nat).
Local Notation hZ := (@euclidean_inner_productP R k).
Local Notation V := (R_n R k).
Local Notation X := (inner_metric_space hZ).
Local Notation N := (inner_norm hZ).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation adj := (@aer_excess_adjusted R).
Variables (T F a g beta C C1 B h : R).
Local Notation d := (E (-adj a)).
Local Notation z := (E (-(g*a))).
Local Notation e := ((a^+20)^-1).
Hypotheses (tp : 0 < T) (logT : L T <= F/2) (fp : 256 <= F)
  (low : F^+2 <= a) (high : a <= T)
  (gp : 0 < g) (g1 : 4*g <= 1) (gb : 4*g <= beta) (big : 40 <= g*F)
  (cn : 0 <= C1) (hn : 0 <= h)
  (prices : 2* `|B|+h+8*C1+320*q%:R <= C) (cf : 4*C <= F).
Variables (qp : (0 < q)%N) (u : 'I_q -> V) (l s : R) (W : seq V).
Local Notation scale := (fun z : V => (l^-1 *: z : X)).
Local Notation list0 := (fun i => scale (u i)).
Local Notation dist := (@aer_list_distance R k q qp u).
Local Notation J := (s^+2*E (-a)).
Local Notation covers A := (forall i, exists w, w \in W /\
  mdist (list0 i) w <= A*Num.sqrt J+8*C1*a^+9*Num.sqrt J).
Local Notation nearest x r := (exists w, w \in W /\ mdist (scale x) w <= r).
Local Notation close0 x s1 := (@aer_excess_near_well R k s1 W e (scale x)).
Local Notation moment x s1 := (@aer_excess_moment R k s1 W (scale x)).

Variable b0 : R.
Local Notation factor := (if (1 < q)%N then E (6*b0) else 0).
Local Notation r := (32*(a^+9*factor)*Num.sqrt J).
Local Notation far := (l*(32*a*s)*(E (6*b0)*Num.sqrt d)).
Local Notation fee := (8*C1*a^+9*Num.sqrt J).
Local Notation label := (exists L : 'I_q -> bool, (forall c, exists i, L i = c) /\
  forall i j, L i != L j -> 10*r <= mdist (list0 i) (list0 j)).
Hypotheses (lp : 0 < l) (sp : 0 < s) (ap : 0 < a).

(** Source for [aer_excess_initial_split]: blueprint ex:initialization.
    The threshold is zero at multiplicity one. No labelling
    of a singleton uses both labels. *)
Theorem aer_excess_initial_split :
    label -> exists g, @aer_separated_groups R k q u g far.
Proof.
move=> [f [onto gap]].
have many : (1 < q)%N.
  have [i fi] := onto true; have [j fj] := onto false.
  have neq : i != j by apply/eqP=> eqn; rewrite eqn fj in fi.
  have hi := ltn_ord i; have hj := ltn_ord j.
  case: (ltnP 1 q)=> // few.
  have eqn : i = j.
    apply: val_inj; change ((i : nat) = (j : nat)).
    have i0 : (i <= 0)%N := leq_trans hi few.
    have j0 : (j <= 0)%N := leq_trans hj few.
    by move: i0 j0; rewrite !leqn0=> /eqP -> /eqP ->.
  by rewrite eqn eqxx in neq.
rewrite (@aer_excess_far_radius R l a b0 s ap sp).
apply: (@aer_excess_physical_split R k q u l lp).
by exists f; split=> //; rewrite many in gap.
Qed.

(** Source for [aer_excess_initial_rough]: blueprint ex:initialization.
    Only the singleton needs the estimate on the earlier
    interval of scales. *)
Theorem aer_excess_initial_rough :
    ((1 < q)%N -> E b0 <= T) -> uniq W -> size W = 1%N ->
    (forall i, exists w, w \in W /\ mdist (list0 i) w <= q%:R*(10*r)+fee) ->
    forall x s1, s/2 <= s1 -> dist x <= B*(l*(2*a*s))*pow d beta ->
      moment x s1 <= z*s1^+2 /\ close0 x s1.
Proof.
move=> short uq size0 covered x s1 range0 bound.
pose A := q%:R*(10*(32*(a^+9*factor))).
have one : (size W <= 1)%N by rewrite size0.
have price : 0 <= factor <= T^+6.
  case: ifP=> many; last by rewrite lexx (exprn_ge0 _ (ltW tp)).
  by rewrite (ltW (real_exponential_positive laws _))
    real_exponential_natural_multiple; exact (lerXn2r 6
      (ltW (real_exponential_positive laws _)) (ltW tp) (short many)).
have cov : covers A.
  have eqn : A*Num.sqrt J = q%:R*(10*r) by rewrite /A; ring.
  by rewrite eqn.
have [_ body single] := @aer_excess_rough R k q T F a g beta C C1 B h
  tp logT fp low high gp g1 gb big cn hn prices cf qp u l s W A
  lp sp uq (or_intror (ex_intro _ factor (conj price erefl))) cov x s1 range0 bound.
exact (conj body (single one)).
Qed.
End ExcessWellsStart.
