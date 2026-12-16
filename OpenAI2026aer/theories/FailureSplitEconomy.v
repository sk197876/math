(** OpenAI (2026), Lemma 7.2. The energy and height thresholds. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From OpenAI2026aer Require Import FailureSplitPrices FailureScale.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitEconomy.
Variables (R : realType) (m l : nat).
Variables (C0 k C1 C2 D v A V d1 : R).
Local Notation cost := (2*64^+m*32 : R).
Local Notation loss := (C0*(4*V+1)*4^+m).
Local Notation price B := (l%:R*(C0+1)*B*C0).
Variables (gamma delta B u ell b : R).
Local Notation r := (delta*ell).
Local Notation t := (gamma*b*ell).
Local Notation d := (D*b^+2).
Local Notation h := (C0*b).
Local Notation amount := (v/32*b^+2*ell^+2*r^+m).
Local Notation scale := (@aer_failure_split_scale R m l C0 k D v A d1 delta B u).
Local Notation area := (A*(4*delta)^+m/2/2^+m/(2*64^+m)).
Local Notation root X := (X*(4*r)*Num.sqrt d).
Variables (e : nat).
Hypotheses (cp : 0 < C0) (kn : 0 <= k) (dp : 0 < D) (vp : 0 < v)
  (ap : 0 < A) (gamma0 : 0 < gamma <= 1) (delta0 : 0 < delta <= 1)
  (diameter : loss*gamma <= v/32)
  (mesh : 128*delta*(1+1) <= 1/512)
  (first : C1*4*Num.sqrt D*delta <= gamma)
  (second : C2*4*Num.sqrt D*delta <= gamma)
  (start : scale) (ep : 0 < ell <= u) (bp : 0 < b <= u).

(** Source for [aer_failure_split_mesh]: blueprint ce:failed.
    Compare the enlarged cell with the parameter ball
    and the smaller displacement with the half radius. *)
Lemma aer_failure_split_mesh :
    [ /\ 0 < r, 128*r*(1+1) <= ell/512, ell/512+128*r <= ell/8,
      128*r <= ell & h*ell <= r/4 ].
Proof.
have /andP[ep0 eu] := ep; have /andP[bp0 bu] := bp.
have rp := mulr_gt0 (andP delta0).1 ep0.
have small : 128*r*(1+1) <= ell/512.
  have hi := ler_wpM2r (ltW ep0) mesh.
  by rewrite [128*delta*(1+1)*ell]mulrAC -[128*delta*ell]mulrA
    [1/512*ell]mulrC div1r in hi.
split=> //; [by lra|by lra|].
have cap := le_trans (ler_wpM2l (ltW cp) bu) (aer_failure_split_height start).
by rewrite [r/4]mulrAC; exact (ler_wpM2r (ltW ep0) cap).
Qed.

(** Source for [aer_failure_split_geometry]: blueprint ce:failed.
    The radius of a chart and the curvature bound
    enter before the smallness of the outer scale. *)
Lemma aer_failure_split_geometry :
    [ /\ ell <= 1, k*ell <= 1/512, k*(4*r) <= 1/16 & h <= 1/16 ].
Proof.
have /andP[ep0 eu] := ep; have /andP[bp0 bu] := bp.
have [rp _ _ small _] := aer_failure_split_mesh.
have ke := le_trans (ler_wpM2l kn eu) (aer_failure_split_width start).
have he := le_trans (ler_wpM2l (ltW cp) bu) (aer_failure_split_height start).
have fraction : (1:R)/512 <= 1/16.
  by rewrite !div1r lef_pV2 ?posrE ?ltr0n // ler_nat.
split=> //; first exact (le_trans eu (andP (aer_failure_split_unit start)).2).
- have small0 : 4*r <= ell by apply: le_trans _ small; rewrite ler_pM2r // ler_nat.
  exact (le_trans (ler_wpM2l kn small0) (le_trans ke fraction)).
have dn := ltW (andP delta0).1.
have mid := ler_peMr (mulr_ge0 (ler0n R 128) dn) (ler1n R 2).
apply: (le_trans he); apply: le_trans _ (le_trans (ler_peMl dn (ler1n R 128))
  (le_trans mid (le_trans mesh fraction))).
by apply: (ler_piMr dn); rewrite invf_le1 ?ler1n ?ltr0n.
Qed.

(** Source for [aer_failure_split_energy_price]: blueprint ce:failed.
    The high-tilt exception has small measure compared
    with the area of the configuration ball. *)
Lemma aer_failure_split_energy_price :
    [ /\ 0 <= d <= d1, d <= 1 & cost*(d*r^+m) <= A*(4*r)^+m/4 ].
Proof.
have /andP[bp0 bu] := bp.
have [rp _ _ _ _] := aer_failure_split_mesh.
have b1 := le_trans bu (andP (aer_failure_split_unit start)).2.
have sq : b^+2 <= u.
  rewrite expr2; exact (le_trans (ler_piMr (ltW bp0) b1) bu).
have dn := mulr_ge0 (ltW dp) (sqr_ge0 b).
have du := ler_wpM2l (ltW dp) sq.
split.
- by rewrite dn (le_trans du (aer_failure_split_energy start)).
- exact (le_trans du (aer_failure_split_light start)).
have cn := mulr_ge0 (mulr_ge0 (ler0n R 2) (exprn_ge0 m (ler0n R 64))) (ler0n R 32).
rewrite mulrA [cost*d]mulrA [(4*r)^+m]exprMn [A*(_*_)]mulrA [(_*r^+m)/4]mulrAC.
exact (ler_wpM2r (ltW (exprn_gt0 m rp)) (le_trans
  (ler_wpM2l (mulr_ge0 cn (ltW dp)) sq) (aer_failure_split_cost start))).
Qed.

(** Source for [aer_failure_split_roots]: blueprint ce:failed.
    Rescale the diameter and both distance estimates
    by the physical fitting radius. *)
Lemma aer_failure_split_roots :
    [ /\ 0 < t, t <= b*ell, root C1 <= t & root C2 <= t ].
Proof.
have /andP[gp g1] := gamma0.
have be := mulr_gt0 (andP bp).1 (andP ep).1.
have root0 X (price0 : X*4*Num.sqrt D*delta <= gamma) : root X <= t.
  rewrite sqrtrM ?(ltW dp) // sqrtr_sqr (gtr0_norm (andP bp).1).
  have same : X*(4*r)*(Num.sqrt D*b) = X*4*Num.sqrt D*delta*(b*ell) by ring.
  by rewrite same -[gamma*b*ell]mulrA; exact (ler_wpM2r (ltW be) price0).
split; [by rewrite -mulrA mulr_gt0| |exact (root0 C1 first)|exact (root0 C2 second)].
by rewrite -mulrA; exact (ler_piMl (ltW be) g1).
Qed.

(** Source for [aer_failure_split_volume]: blueprint ce:failed,
    eq:ce:charge. The two constants used for the height
    separation and the horizontal area are positive. *)
Lemma aer_failure_split_volume :
    0 < gamma/12 /\ 0 < area /\
    2*64^+m*(area*ell^+m) <= A*(4*r)^+m/2/2^+m.
Proof.
have p2 := ltr0n R 2.
have area0 : 0 < area := divr_gt0 (divr_gt0 (divr_gt0
  (mulr_gt0 ap (exprn_gt0 m (mulr_gt0 (ltr0n R 4) (andP delta0).1))) p2)
  (exprn_gt0 m p2)) (mulr_gt0 p2 (exprn_gt0 m (ltr0n R 64))).
split; first exact (divr_gt0 (andP gamma0).1 (ltr0n R 12)).
split=> //.
have den := mulr_gt0 p2 (exprn_gt0 m (ltr0n R 64)).
rewrite mulrA [2*64^+m*area]mulrC divfK ?lt0r_neq0 // [4*r]mulrA.
by rewrite !exprMn le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_failure_split_distance]: blueprint eq:ce:charge. *)
Lemma aer_failure_split_distance : ell^+e <= b*ell -> 12*(gamma/12)*ell^+e <= t.
Proof.
move=> le.
rewrite [12*(_/12)]mulrC divfK ?lt0r_neq0 ?ltr0n // -[gamma*b*ell]mulrA.
exact (ler_wpM2l (ltW (andP gamma0).1) le).
Qed.

(** Source for [aer_failure_split_power]: blueprint eq:ce:charge.
    Restore the factor ell lost in normalising a height.
    The extra exponent in b is exactly e-1. *)
Lemma aer_failure_split_power (s : R) (j : nat) :
    (j < e)%N -> 0 < s <= 1 ->
    ell^+e <= s^+j*(ell/s)^+e.-1*ell.
Proof.
move=> je /andP[sp s1].
have ep0 := (andP ep).1.
have high : (0 < e)%N := leq_ltn_trans (leq0n _) je.
have order : (j <= e.-1)%N by rewrite -ltnS (prednK high).
have eqn : ell^+e.-1 = s^+e.-1*(ell/s)^+e.-1.
  by rewrite -exprMn [s*(ell/s)]mulrC divfK ?(gt_eqF sp).
rewrite -{1}(prednK high) exprSr eqn.
apply: (ler_wpM2r (ltW ep0)); apply: (ler_wpM2r (ltW (exprn_gt0 _ (divr_gt0 ep0 sp)))).
exact (aer_failure_powers (introT andP (conj (ltW sp) s1)) order).
Qed.
End FailureSplitEconomy.
