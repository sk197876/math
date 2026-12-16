(** OpenAI (2026), Section 5.4. The rough height estimate on the support. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric Hom MetricSubsetBackground.
From OpenAI2026aer Require Import NormalList ListMatching.

From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import SeparationGroups ExcessWells ExcessWellBody
  ExcessAdjusted ExcessListDistance ExcessRoughPrice ExcessMomentRate.
From Federer Require Import RealPower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessRough.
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
Variables (A : R).
Hypotheses (lp : 0 < l) (sp : 0 < s) (uq : uniq W)
  (admissible : (exists p, p <= T /\ A = p*h) \/
    (exists r, 0 <= r <= T^+6 /\ A = q%:R*(10*(32*(a^+9*r)))))
  (covered : covers A).

(** Source for [aer_excess_rough_error]: blueprint eq:ex:rough-height. *)
Lemma aer_excess_rough_error : 0 <= z /\ z <= e /\ e <= 1.
Proof.
have pos := lt_le_trans (ltr0n R 256) fp.
have edge := le_trans (ler_peMr (ltW pos)
  (le_trans (ler1n R 256) fp)) (ltac:(by rewrite -expr2) : F*F <= a).
have a1 := le_trans (le_trans (ler1n R 256) fp) edge.
have part : F^+2/2 <= a by have := sqr_ge0 F; move: low; lra.
have first : 2*20%:R <= g*F by move: big; lra.
have [big0 _ one small] := @aer_excess_moment_allowance R T F a g 20
  (ltW pos) logT a1 part high gp first.
have zn := ltW (real_exponential_positive laws (-(g*a))).
by split=> //; split=> //; exact (le_trans (ler_peMr zn big0) small).
Qed.

(** Source for [aer_excess_rough]: blueprint eq:ex:rough-height
    and eq:ex:moment-derivative. The rough height estimate
    suffices for the scale derivative and, for one well,
    for the full quadratic estimate. *)
Theorem aer_excess_rough (x : V) (s1 : R) :
    s/2 <= s1 ->
    dist x <= B*(l*(2*a*s))*pow d beta ->
    [ /\ nearest x (z*s1), moment x s1 <= z*s1^+2 &
      (size W <= 1)%N -> close0 x s1 ].
Proof.
move=> short bound.
have len : dist x <= l*(B*(2*a*s)*pow d beta).
  by apply: (le_trans bound); rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have [w [ww close]] := @aer_excess_list_distance R k q qp u l lp W x _ _ len covered.
rewrite -mulrDl in close.
have cap := @aer_excess_rough_price R T F a g beta C C1 B h q%:R
  tp logT fp low high gp g1 gb (ltac:(by move: big; lra))
  cn hn (ler0n R q) prices cf A admissible s s1 _ sp short close.
have near0 : nearest x (z*s1) by exists w.
have [zn [de e1]] := aer_excess_rough_error.
have pos := lt_le_trans (divr_gt0 sp (ltr0n R 2)) short.
split=> //.
- exact (@aer_excess_list_moment R k W s1 z (scale x) pos zn (le_trans de e1) near0 uq).
exact (@aer_excess_list_single R k W s1 z e (scale x) pos de near0).
Qed.
End ExcessRough.
