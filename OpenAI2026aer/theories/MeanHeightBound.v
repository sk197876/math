(** OpenAI (2026), Lemma 2.1(4) and Proposition 8.4.
    A trace bound for the squared displacement on the inner ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section MeanHeightBound.
Variable R : realType.

(** Source for [aer_mean_height_coefficient]: blueprint in:finish,
    eq:in:highermoment. For the direct mean value estimate let M
    bound the squared mean curvature divided by H. *)
Definition aer_mean_height_coefficient (m k M : R) :=
  4*(1+2 * m*k^+2+M).

(** Source for [aer_mean_height_trace]: blueprint in:frequency,
    eq:in:normalflux. Keep half the tilt in the lower bound. *)
Lemma aer_mean_height_trace (m k M H e z h q j : R) :
  0 <= m -> 0 <= M -> 0 <= H -> 0 <= e -> 4*k*z <= 1 ->
  h^+2 <= M*H -> `|q| <= h*z ->
  `|j-(e-q)| <= m*(2*(k*z)^+2) + 2*(k*z)*e ->
  e/2 - (1+2 * m*k^+2+M)*(z^+2+H) <= j.
Proof.
move=> m0 mM hp ep small high mixed trace.
have qh := le_trans (ler_norm q) mixed.
have q0 : q <= z^+2 + M*H.
  have := sqr_ge0 (z-h); have := sqr_ge0 z; have := sqr_ge0 h.
  rewrite !expr2 in high *; nra.
have le := ler_wpM2r ep small.
have lo := ler_norm (-(j-(e-q))); rewrite normrN in lo.
have lower := le_trans lo trace.
have extra := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2) m0) (sqr_ge0 k)) hp.
have other := mulr_ge0 mM (sqr_ge0 z).
clear trace mixed lo qh high small mM ep m0.
rewrite exprMn in lower; lra.
Qed.

(** Source for [aer_mean_height_mixed]: blueprint in:finish,
    eq:in:highermoment, and lt:new-tilt, item:lt:tilt:e.
    The mixed derivative of the radial factor costs at most
    half the tilt and half the positive radial term. *)
Lemma aer_mean_height_mixed (L s z D e f : R) :
  0 <= L -> 32*L*s^+2 <= 1 -> D^+2 = 2*e ->
  `|f| <= D*z*s -> -(e/2+L*z^+2/2) <= 4*L*f.
Proof.
move=> lp small dist mix.
have hf : -f <= D*z*s by rewrite (le_trans (ler_norm _)) // normrN.
have cross := ler_wpM2l (mulr_ge0 (ler0n R 4) lp) hf.
have bound := ler_wpM2r (mulr_ge0 lp (sqr_ge0 z)) small.
have sq := sqr_ge0 (D/2-4*L*z*s).
clear lp hf small mix.
rewrite !expr2 in bound sq dist *; lra.
Qed.

(** Source for [aer_mean_height_bound]: blueprint lt:monotonicity,
    item:lt:mon:mean, and in:finish, eq:in:highermoment. The field
    is half the gradient of (1 + L s^2)(z^2 + H). *)
Theorem aer_mean_height_bound (m k M H e z h q j D s f : R) :
  let L := aer_mean_height_coefficient m k M in
  1 <= m -> 0 <= M -> 0 <= H -> 0 <= e -> 4*k*z <= 1 ->
  h^+2 <= M*H -> `|q| <= h*z ->
  `|j-(e-q)| <= m*(2*(k*z)^+2) + 2*(k*z)*e ->
  32*L*s^+2 <= 1 -> D^+2 = 2*e -> `|f| <= D*z*s ->
  0 <= (1+L*s^+2)*j + L*(z^+2+H) * m + 4*L*f.
Proof.
move=> L m1 mp hp ep small high mixed trace bound dist mix.
have m0 := le_trans ler01 m1.
have low := aer_mean_height_trace m0 mp hp ep small high mixed trace.
have c0 := addr_ge0 (addr_ge0 ler01
  (mulr_ge0 (mulr_ge0 (ler0n R 2) m0) (sqr_ge0 k))) mp.
have lp : 0 <= L := mulr_ge0 (ler0n R 4) c0.
have err := aer_mean_height_mixed lp bound dist mix.
have Ls := mulr_ge0 lp (sqr_ge0 s).
have s1 : L*s^+2 <= 1.
  rewrite -mulrA in bound.
  by apply: (le_trans _ bound); rewrite -{1}[L*_]mul1r ler_wpM2r // ler1n.
have ls := addr_ge0 ler01 Ls.
have t0 := addr_ge0 (sqr_ge0 z) hp.
have main := ler_wpM2l ls low.
have extra := mulr_ge0 Ls ep.
have upper := ler_wpM2r (mulr_ge0 c0 t0) s1.
have dim := ler_wpM2l (mulr_ge0 lp t0) m1.
have spare := mulr_ge0 lp hp.
clear low m0 m1 c0 lp Ls ls t0 bound dist mix trace mixed high small s1 ep mp hp.
rewrite /L /aer_mean_height_coefficient in main extra upper dim spare err *; lra.
Qed.

End MeanHeightBound.
