(** OpenAI (2026), Section 5. Absorbing the fixed costs of the comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower
  CircularTrigonometryUP CircularTrigonometrySealed EuclideanBallVolume.
From OpenAI2026aer Require Import SignedExcessRates ExcessDomainScalar
  ExcessRegularTime NearHitGaussian ExcessConfigurationScale ChargeKernel
  ExcessVerticalPrice ExcessCoverTolerance ExcessGeometricTotal ExcessParameters.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessThresholds.
Variable R : realType.
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Variables (n m q : nat) (k A0 B0 C1 : R) (Cp : R -> R)
  (ts D0 Q0 L0 tg b p3 g0 C3 M3 h2 : R).
Local Notation Jm := (pow (2*pi) (-(m%:R/2))).
Local Notation top := (A0*euclidean_unit_ball_volume R m).
Local Notation Lm := (q%:R*2^+m : R).
Local Notation B3 := (L0*pow 2 (10-2)).
Local Notation C0 := (@aer_excess_scalar_price R m q k A0 B0).
Local Notation B1 := (1+(Q0+3)).
Local Notation B2 := ((B1+1)*(1+@aer_near_hit_factor R m)).
Local Notation L1 := (@aer_excess_regular_constant R 10 B2 L0).
Local Notation A3 := ((D0+1)*(Lm+B3+1)).
Local Notation K3 := (@aer_excess_geometric_constant R n).
Local Notation H3 := (17+12*n%:R+m%:R : R).
Local Notation X3 := (@aer_iterated_exp R (q.-1 * 2)%N 0).
Local Notation D3 := (1+8*L0*8*(8*C0)^+2).
Local Notation rate := (@aer_signed_rate R q).

(** Source for [aer_excess_thresholds]: blueprint ex:initialization
    and ex:bands. All costs in this list are independent
    of the starting chart and the level. *)
Record aer_excess_thresholds (F : R) : Prop := {
  aer_excess_thresholds_start :
    [ /\ 256 <= F, exp0 128 <= F, ts <= F, tg <= F & log0 (5*2^+m) <= F ];
  aer_excess_thresholds_height :
    [ /\ 46 <= g0*F, K3*b <= g0*F, 40*q%:R <= F, H3*A3 <= F & 4*C3 <= F ];
  aer_excess_thresholds_cover :
    [ /\ M3*4^+8 <= F, h2 <= F, 320*q%:R+8*C1 <= F,
      2*Cp p3 <= F & 1+q%:R*top <= F ];
  aer_excess_thresholds_volume :
    [ /\ Lm+B3 <= F, A3 <= F, Jm*2^+m <= F, 16*C0*L0 <= F & D3 <= F ];
  aer_excess_thresholds_bands :
    [ /\ 32*(L1+1) <= F, 1 <= log0 F & X3 <= (log0 F)^+3 ]
}.

(** Source for [aer_excess_thresholds_exist]: blueprint
    ex:new-band-spacing and sx:new-growth. *)
Theorem aer_excess_thresholds_exist :
    (0 < q)%N -> 0 < g0 ->
    exists t0 : R, 1 < t0 /\ forall T, t0 <= T -> aer_excess_thresholds (rate T).
Proof.
move=> qp gp.
pose x1 := Num.max (Num.max 256 (exp0 128)) (Num.max ts (Num.max tg (log0 (5*2^+m)))).
pose x2 := Num.max (Num.max (46/g0) (K3*b/g0))
  (Num.max (40*q%:R) (Num.max (H3*A3) (4*C3))).
pose x3 := Num.max (Num.max (M3*4^+8) h2)
  (Num.max (320*q%:R+8*C1) (Num.max (2*Cp p3) (1+q%:R*top))).
pose x4 := Num.max (Num.max (Lm+B3) A3)
  (Num.max (Jm*2^+m) (Num.max (16*C0*L0) D3)).
pose x5 := Num.max (32*(L1+1)) (exp0 X3).
pose x := Num.max (Num.max x1 x2) (Num.max x3 (Num.max x4 x5)).
have [t0 [t1 growth]] := @aer_excess_parameters_large R q x qp.
exists t0; split=> // T tt.
have [_ _ _ lo _] := growth T tt.
pose F := rate T.
rewrite /x !ge_max in lo.
move/andP: lo=> [/andP[h1 h2'] /andP[h3 /andP[h4 h5]]].
move/andP: h1=> [/andP[large big] /andP[start /andP[begin wide]]].
move/andP: h2'=> [/andP[pay fit] /andP[many /andP[cheap rough]]].
move/andP: h3=> [/andP[ec hd] /andP[gap /andP[point vol]]].
move/andP: h4=> [/andP[area0 tail] /andP[peak /andP[margin total]]].
have [first iter] := andP h5.
have fp : 0 < F := lt_le_trans (ltr0n R 256) large.
have lr : 128 <= log0 F by rewrite -real_exponential_order
  (real_exponential_logarithm laws fp).
have ip : X3 <= log0 F by rewrite -real_exponential_order
  (real_exponential_logarithm laws fp).
have high : 1 <= log0 F := le_trans (ler1n R 128) lr.
rewrite ler_pdivrMr // [leRHS]mulrC in pay.
rewrite ler_pdivrMr // [leRHS]mulrC in fit.
constructor; split=> //.
change (is_true (X3 <= (log0 F)^+3)).
apply: (le_trans ip); rewrite -[leLHS]expr1.
exact (ler_weXn2l high (isT : (1 <= 3)%N)).
Qed.
End ExcessThresholds.
