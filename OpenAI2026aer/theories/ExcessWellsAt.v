(** OpenAI (2026), `5.4. The well estimates at a time of a stage. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric Hom MetricSubsetBackground.
From OpenAI2026aer Require Import NormalList ListMatching.

From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import SeparationGroups ExcessWells ExcessWellBody
  ExcessAdjusted ExcessRoughPrice ExcessMomentRate.
From Federer Require Import RealPower.
From OpenAI2026aer Require Import ExcessListDistance ExcessRough ExcessListSplit
  ExcessSeparationPrice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessWellsAt.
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

Variables (v : 'I_q -> V) (b0 b d0 p : R).
Local Notation factor := (E (d0*b)).
Local Notation gap := (factor* p*Num.sqrt J).
Local Notation tol := (p*h*Num.sqrt J).
Local Notation fee := (8*C1*a^+9*Num.sqrt J).
Local Notation r := (32*(a^+9*E (6*b0))*Num.sqrt J).
Local Notation far := (l*(32*a*s)*(E (6*b0)*Num.sqrt d)).
Local Notation sm := (fun i => scale (v i)).
Hypotheses (lp : 0 < l) (sp : 0 < s) (uq : uniq W)
  (one : 1 <= p) (price : p <= T)
  (b1 : 1 <= b) (log0 : L a <= b) (bn : 0 <= b0) (cap : b0 <= b)
  (wide : 36+(640*q%:R+2*(h+8*C1)+32) <= d0)
  (ap : 1 <= a)
  (step : aer_matches sm list0 fee)
  (covered : forall i, exists w, w \in W /\ mdist (w : X) (sm i) <= tol)
  (rep : forall w, w \in W -> exists i, mdist (w : X) (sm i) <= tol)
  (separate : forall x y, x \in W -> y \in W -> x != y -> gap <= mdist (x : X) y).

(** Source for [aer_excess_wells_at]: blueprint eq:ex:rough-height,
    eq:ex:transition and eq:ex:multiplier-bounds. A nontrivial
    split gives the far-tilt set used in both first variations.
    With a single well the second alternative is superfluous. *)
Theorem aer_excess_wells_at :
    ((1 < size W)%N -> exists g, @aer_separated_groups R k q u g far) /\
    forall x, dist x <= B*(l*(2*a*s))*pow d beta ->
      moment x s <= z*s^+2 /\
      (close0 x s \/ ((1 < size W)%N /\ far < dist x)).
Proof.
have jp := mulr_gt0 (exprn_gt0 2 sp) (real_exponential_positive laws (-a)).
have root : 0 < Num.sqrt J by rewrite sqrtr_gt0.
have pos := lt_le_trans ltr01 ap.
have eqn : far = l*r := @aer_excess_far_radius R l a b0 s pos sp.
have [first close] := @aer_excess_separation_price R a b b0 d0 C1 h q%:R p
  (Num.sqrt J) ap b1 log0 bn cap cn hn (ler0n R q) one root wide.
split.
- move=> many; rewrite eqn.
  apply: (@aer_excess_physical_split R k q u l lp r).
  have rn := ltW (mulr_gt0 (mulr_gt0 (ltr0n R 32) (mulr_gt0 (exprn_gt0 9 pos)
    (real_exponential_positive laws (6*b0)))) root).
  apply: (@aer_excess_list_split R X q sm list0 W tol fee r gap
    rn first uq many separate rep).
  by have [sigma cost] := step; move=> i; exists (sigma i); rewrite inner_metric_distanceE.
move=> x bound.
have cov : covers (p*h).
  apply: (@aer_excess_list_coverage R X q sm list0 W tol fee _ covered).
  have [sigma cost] := aer_matches_sym step.
  by move=> i; exists (sigma i); rewrite inner_metric_distanceE.
have [rough body single] := @aer_excess_rough R k q T F a g beta C C1 B h
  tp logT fp low high gp g1 gb big cn hn prices cf qp u l s W (p*h)
  lp sp uq (or_introl (ex_intro _ p (conj price erefl))) cov x s (ltac:(by move: sp; lra)) bound.
split=> //.
case: (ltnP 1 (size W))=> count; last by left; exact (single count).
case: (ltrP far (dist x))=> bad; first by right.
left; rewrite eqn in bad.
have [_ [de _]] := @aer_excess_rough_error R T F a g logT fp low high gp big.
have gn := ltW (mulr_gt0 (mulr_gt0 (real_exponential_positive laws (d0*b))
  (lt_le_trans ltr01 one)) root).
apply: (@aer_excess_list_near R k W s z e (scale x) sp de rough gap gn separate).
have [w [ww good]] := @aer_excess_list_distance R k q qp u l lp W x r (tol+fee) bad cov.
by exists w; split=> //; exact (le_trans good close).
Qed.
End ExcessWellsAt.
