(** Menne (2013), Lemma 3.6, p. 725. Sum the local
    interpolation bounds before applying the weak Hessian estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring.
From Federer Require Import RealPower.
From Menne2013 Require Import InteriorInterpolationScale.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section InteriorInterpolationPackedEstimate.
Variables (R : realType) (m : nat).
Variable gamma : R.
Local Notation P := (@real_power R).
Local Notation sigma := (m%:R+gamma).
Local Notation kappa := (m%:R+gamma+1).

Theorem menne_3_6_interpolation_packed_estimate (J : finType)
    (r eta A B Gamma H E b H0 : R) (moments : J -> R) :
  0 < r -> 0 < eta -> 0 <= A -> 0 <= B -> 0 <= Gamma -> 0 <= H -> 0 <= E ->
  (#|J|%:R : R)*((eta*r)/4)^+m <= r^+m ->
  (forall j, moments j <= A*P (eta*r) sigma*H+B/(eta*r)*E) ->
  b <= \sum_j moments j ->
  H0 <= Gamma*P r (-sigma)*b ->
  P r kappa*H0 <=
    (Gamma*(4:R)^+m*A*P eta gamma)*(P r kappa*H)+
      (Gamma*(4/eta)^+m*(B/eta))*E.
Proof.
move=> hr heta hA hB hGamma hH hE hPack hPieces hSum hRaw.
pose C := A*P (eta*r) sigma*H+B/(eta*r)*E.
have hBnd : b <= (#|J|%:R : R)*C.
  have h : (\sum_j moments j) <= \sum_(j : J) C.
    by apply: ler_sum=> j _; exact: hPieces.
  have e : (\sum_(j : J) C) = (#|J|%:R : R)*C.
    by rewrite sumr_const cardT mulr_natl.
  rewrite e in h.
  exact (le_trans hSum h).
have hPow := real_power_nonnegative r (-sigma).
have hH0 := le_trans hRaw (ler_wpM2l (mulr_ge0 hGamma hPow) hBnd).
have hScaled := ler_wpM2l (real_power_nonnegative r kappa) hH0.
have h := @menne_3_6_interpolation_radius_scaling R m gamma r eta (#|J|%:R) A B H E
  hr heta (ler0n R _) hA hB hH hE hPack.
have h' := ler_wpM2l hGamma h.
apply: le_trans hScaled _.
have eLeft : P r kappa*(Gamma*P r (-sigma)*(#|J|%:R*C)) =
    Gamma*(P r kappa*(P r (-sigma)*(#|J|%:R*C))) by ring.
have eRight :
    Gamma*(((4:R)^+m*A*P eta gamma)*(P r kappa*H)+(4/eta)^+m*(B/eta)*E) =
    (Gamma*(4:R)^+m*A*P eta gamma)*(P r kappa*H)+(Gamma*(4/eta)^+m*(B/eta))*E by ring.
rewrite eLeft -eRight.
exact h'.
Qed.
End InteriorInterpolationPackedEstimate.
