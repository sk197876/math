(** OpenAI (2026), Lemma 7.1. Summable errors in horizontal transport *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
From OpenAI2026aer Require Import FitInitialJet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassPrice.
Variables (R : realType) (m : nat) (cap slope beta energy : R).
Local Notation factor := (m%:R*(1+74):R).


(** Source for [aer_fit_mass_price]: blueprint ce:fit.
    The factor two to the dimension changes the
    normalisation to the next smaller radius. *)
Definition aer_fit_mass_price :=
  factor*(slope*120*cap+(1+1)*(`|energy+1|*beta*cap))*2^+m.

(** Source for [aer_fit_mass_price_ge0]: blueprint ce:fit. *)
Lemma aer_fit_mass_price_ge0 :
  0 <= cap -> 0 <= slope -> 0 <= beta -> 0 <= aer_fit_mass_price.
Proof.
move=> cp sp bp.
have fn := mulr_ge0 (ler0n R m) (addr_ge0 ler01 (ler0n R 74)).
have left := mulr_ge0 (mulr_ge0 sp (ler0n R 120)) cp.
have right := mulr_ge0 (addr_ge0 ler01 ler01)
  (mulr_ge0 (mulr_ge0 (normr_ge0 (energy+1)) bp) cp).
exact (mulr_ge0 (mulr_ge0 fn (addr_ge0 left right)) (exprn_ge0 m (ler0n R 2))).
Qed.

Variables (M ell s mass : R) (j : nat).
Local Notation h := (M*(ell/s)^+j).
Local Notation amp := (beta*h).
Local Notation error := (aer_fit_mass_price*(M*(ell/s))).
Local Notation theta := (slope*M*(120*ell/s)).
Local Notation price := (factor*(theta*mass+(1+1)*((energy+1)*amp*mass))).

(** Source for [aer_fit_mass_price_bound]: blueprint ce:fit.
    The slope error is linear in the ratio of radii.
    The excess term has at least as much decay. *)
Theorem aer_fit_mass_price_bound :
  0 <= slope -> 0 <= beta -> 0 <= M -> 0 < ell <= s -> (0 < j)%N ->
  0 <= mass <= cap*ell^+m -> price <= error*(ell/2)^+m.
Proof.
move=> sp bp mp /andP[ep es] jp /andP[positive bound].
have ss := lt_le_trans ep es.
have ratio : 0 <= ell/s <= 1.
  by rewrite (divr_ge0 (ltW ep) (ltW ss)) ler_pdivrMr // mul1r.
have drop := @aer_fit_power_drop R (ell/s) 1 j ratio jp.
rewrite expr1 in drop.
have le := ler_wpM2l bp (ler_wpM2l mp drop).
have theta0 : 0 <= theta := mulr_ge0 (mulr_ge0 sp mp) (divr_ge0 (mulr_ge0 (ler0n R 120) (ltW ep)) (ltW ss)).
have np : 0 <= amp by rewrite mulr_ge0 // mulr_ge0 // exprn_ge0 //; exact (andP ratio).1.
have cost := ler_wpM2r positive (ler_wpM2r np (ler_norm (energy+1))).
have gain := ler_pM (mulr_ge0 (normr_ge0 (energy+1)) np) positive (ler_wpM2l (normr_ge0 (energy+1)) le) bound.
have fc := mulr_ge0 (ler0n R m) (addr_ge0 ler01 (ler0n R 74)).
have two : 0 <= (1:R)+1 := addr_ge0 ler01 ler01.
apply: le_trans (ler_wpM2l fc (lerD (ler_wpM2l theta0 bound)
  (ler_wpM2l two (le_trans cost gain)))) _.
have div2 : 2^+m*(ell/2)^+m = ell^+m.
  by rewrite -exprMn mulrC divfK ?gt_eqF // ltr0n.
rewrite le_eqVlt; apply/orP; left; apply/eqP.
rewrite /aer_fit_mass_price (mulrAC _ (2^+m) (M*(ell/s)))
  -(mulrA _ (2^+m) ((ell/2)^+m)) div2.
ring.
Qed.
End FitMassPrice.
