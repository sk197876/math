(** OpenAI (2026), Lemma 7.2. Scalar estimates on a cell. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From OpenAI2026aer Require Import FailureSplitPrices FailureSplitEconomy FailureSplitBalance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitBounds.
Variables (R : realType) (m l Q : nat).
Variables (C0 k C1 C2 D v A top d1 B gamma delta ell b : R) (e : nat).
Local Notation r := (delta*ell).
Local Notation t := (gamma*b*ell).
Local Notation d := (D*b^+2).
Local Notation h := (C0*b).
Local Notation area := (A*(4*delta)^+m/2/2^+m/(2*64^+m)).
Local Notation root X := (X*(4*r)*Num.sqrt d).
Local Notation V := (1+Q%:R*top).
Local Notation cost := (2*64^+m*32 : R).
Local Notation loss := (C0*(4*V+1)*4^+m).

(** Source for [aer_failure_split_bounds]: blueprint ce:failed
    and eq:ce:charge. These inequalities are independent
    of the chart, the list and the centre of the cell. *)
Record aer_failure_split_bounds : Prop := {
  aer_failure_split_scales : [ /\ 0 < C0, 0 <= k, 0 < b, 0 < ell & 0 < B ];
  aer_failure_split_margins :
    [ /\ 0 < r, 128*r*(1+1) <= ell/512, ell/512+128*r <= ell/8,
      128*r <= ell & h*ell <= r/4 ];
  aer_failure_split_narrow :
    [ /\ ell <= 1, k*ell <= 1/512, k*(4*r) <= 1/16 & h <= 1/16 ];
  aer_failure_split_smallness :
    [ /\ 0 <= d <= d1, d <= 1 & cost*(d*r^+m) <= A*(4*r)^+m/4 ];
  aer_failure_split_tolerance :
    [ /\ 0 < t, t <= b*ell, root C1 <= t & root C2 <= t ];
  aer_failure_split_size : 2*64^+m*(area*ell^+m) <= A*(4*r)^+m/2/2^+m;
  aer_failure_split_separation : 12*(gamma/12)*ell^+e <= t;
  aer_failure_split_strict : forall x w v0,
    x <= h*ell+root C1 -> v0 <= top*(4*r)^+m ->
    w <= d*(4*r/2)^+m+Q%:R*v0 ->
    2*(l%:R*(x*(B*(C0*b^+2*ell*ell^+m)))+
      h*ell*(4*t*w+t*(4*r)^+m)) < v/4*b^+2*ell^+2*r^+m
}.

(** Source for [aer_failure_split_bounds_make]: blueprint ce:failed.
    Restore all physical units at the chosen scale. *)
Theorem aer_failure_split_bounds_make u :
    0 < C0 -> 0 <= k -> 0 < D -> 0 < v -> 0 < A ->
    0 < gamma <= 1 -> 0 < delta <= 1 -> 0 < B ->
    loss*gamma <= v/32 -> 128*delta*(1+1) <= 1/512 ->
    C1*4*Num.sqrt D*delta <= gamma -> C2*4*Num.sqrt D*delta <= gamma ->
    @aer_failure_split_scale R m l C0 k D v A d1 delta B u ->
    0 < ell <= u -> 0 < b <= u -> ell^+e <= b*ell ->
    aer_failure_split_bounds.
Proof.
move=> cp kn dp vp ap gp rp pp diam grid first second start ep bp power.
have high := @aer_failure_split_energy_price R m l C0 k D v A d1 delta B u ell b
  cp dp rp grid start ep bp.
have roots := @aer_failure_split_roots R C1 C2 D gamma delta u ell b dp gp first second ep bp.
constructor.
- by split=> //; [exact (andP bp).1|exact (andP ep).1].
- exact (@aer_failure_split_mesh R m l C0 k D v A d1 delta B u ell b cp rp grid start ep bp).
- exact (@aer_failure_split_geometry R m l C0 k D v A d1 delta B u ell b cp kn rp grid start ep bp).
- exact high.
- exact roots.
- exact (@aer_failure_split_volume R m A gamma delta ell ap gp rp).2.2.
- exact (@aer_failure_split_distance R gamma ell b e gp power).
move=> x w v0 x0 top0 bound.
have [_ light _] := high.
have [_ t0 t1 _] := roots.
have size0 := @aer_failure_split_reference R m D delta u ell b rp ep Q top w v0
  light top0 bound.
exact (@aer_failure_split_balance R m l C0 k C1 D v A V d1 gamma delta B u ell b
  cp vp gp rp diam start ep bp x w pp x0 t1 t0 size0).
Qed.
End FailureSplitBounds.
