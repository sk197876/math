(** OpenAI (2026), Lemma 5.2. The thresholds in the chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates GaussianBalance ScaledVariation
  SeparationChartScales ExcessErrorRate ExcessParameters ExcessLargeParameters ExcessReserve ContactBad.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessPathPrices.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).


Variables (m n : nat) (k kappa A D c r d1 N L0 : R).
Local Notation B := (A*(k*4)).
Local Notation C := (@aer_gaussian_error_constant R m n k B).
Local Notation J := (@aer_gaussian_transition_constant R n).
Local Notation b0 := (@aer_contact_ball_constant R m).
Local Notation rho := (@aer_excess_roof R).
Local Notation eta := (fun F => E (-(2*F))).

(** Source for [aer_excess_path_prices]: blueprint ex:new-path and
    eq:ex:derivatives. The same choice supplies the
    horizontal comparison, the cell estimate and
    the reserve for the radial inequality. *)
Record aer_excess_path_prices (T F : R) : Prop := {
  aer_excess_prices_levels :
    [ /\ 1 < T, 20 <= F, L T <= F/2, F^+4 <= T & 20*L T <= F ];
  aer_excess_prices_dimension :
    [ /\ 16*(m%:R+1) <= F, N <= F, L0 <= F, 8*(m%:R+1) <= F & 4*1*(5*2^+m) <= F ];
  aer_excess_prices_roof :
    [ /\ 0 < eta F <= 1, rho T F <= 1, rho T F <= c*(eta F)^+2/T^+2 &
      2*T*rho T F <= 1 ];
  aer_excess_prices_chart :
    [ /\ kappa^-1 <= F, 16*k <= kappa*T, 8*C <= F & 4*(C+J*D)*(5*2^+m) <= F ];
  aer_excess_prices_cells :
    [ /\ r^-1 <= F, L (b0^-1) <= F, L 80 <= F, E (-(F^+2/2)) <= d1 & E (-F) <= d1 ]
}.

(** Source for [aer_excess_path_prices_large]: blueprint eq:ex:bank.
    The initial level F² absorbs fixed powers of
    the logarithm of T. All chart constants have
    already been fixed. *)
Theorem aer_excess_path_prices_large (q : nat) :
    (0 < q)%N -> 0 < kappa -> 0 < c -> 0 < d1 ->
    exists t0 : R, 1 < t0 /\ forall T, t0 <= T ->
      aer_excess_path_prices T (rate q T).
Proof.
move=> qp kp cp dp.
pose a := Num.max (Num.max 20 (16*(m%:R+1))) (Num.max (Num.max N L0) (4*1*(5*2^+m))).
pose b := Num.max (Num.max (kappa^-1) (16*k/kappa))
  (Num.max (8*C) (4*(C+J*D)*(5*2^+m))).
pose e := Num.max (Num.max (Num.max (c^-1) (r^-1)) (L (b0^-1))) (Num.max (L 80) (d1^-1)).
have [t0 [t1 plan]] := @aer_excess_reserve_parameters R q 20
  (Num.max a (Num.max b e)) qp.
exists t0; split=> // T tt.
have [[big _ lt le small] logT gains] := plan _ tt.
pose F := rate q T.
rewrite /a /b /e !ge_max in le.
move/andP: le=> [/andP[/andP[f20 dim] /andP[/andP[nf lf] tail]]
  /andP[/andP[/andP[low wide] /andP[cheap far]]
    /andP[/andP[/andP[cc rc] bc] /andP[ec dc]]]].
have f4 : 4 <= F := le_trans (ltac:(by rewrite ler_nat) : (4:R) <= 20) f20.
have f1 := le_trans (ler1n R 4) f4.
have m0 := addr_ge0 (ler0n R m) (ler01 : (0:R) <= 1).
have dim0 := le_trans (ler_wpM2r m0 (ltac:(by rewrite ler_nat) : (8:R) <= 16)) dim.
have [ep /andP[_ short] tight _] := @aer_excess_roof_range R T F big f4 lt c cp cc.
have room := @aer_excess_patch_room R T F big f4 logT.
have top : F <= T.
  have hi := ler_weXn2l f1 (isT : (1 <= 4)%N).
  by rewrite expr1 in hi; exact (le_trans hi small).
have thin : 16*k <= kappa*T.
  by have := le_trans wide top; rewrite ler_pdivrMr // [T*kappa]mulrC.
have tiny : E (-F) <= d1.
  rewrite real_exponential_negative_inverse -[leRHS]invrK
    (lef_pV2 (real_exponential_positive laws _) (ltac:(by rewrite invr_gt0) : 0 < d1^-1)).
  by have := real_exponential_tangent laws F; move: dc; rewrite -/F; lra.
have tiny0 : E (-(F^+2/2)) <= d1.
  apply: (le_trans _ tiny); rewrite real_exponential_order lerN2.
  by move: f4; nra.
by constructor.
Qed.
End ExcessPathPrices.
