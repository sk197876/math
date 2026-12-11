(** Federer (1969), 5.2.3, p. 536: convergence of the actual
    energies of compactly supported tests and their derivatives
    under uniform approximation on the common support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import RealNormUP MeasureUP MeasureBasic MeasureSubsetIntegral
  SummableRealFunctionUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticEnergyRegularization.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EnergySeqLimit.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variables U K : set X.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Hypothesis hK : measure_measurable mu K.
Variable mass : R.
Hypothesis hMass : mu K = mass%:E.
Variable A : X -> S_m V R^o 2.
Variable M : R.
Hypothesis hM : 0<=M.
Hypothesis hA : forall x, U x ->
  (symmetric_operator_norm hN.1 (fun z : R^o => (`|z|)%R) (A x) <= M%:E)%E.
Local Notation E := (fun (f g : X -> V) (a : R) =>
  is_measure_subset_integral mu U (real_total_integrand (fun x =>
    elliptic_form_value (A x) (f x) (g x))) a%:E).

(** Source for [elliptic_energy_compact_uniform_limit]: the
    energy limit used when regularizing the p. 536 tests in
    Federer 5.2.3. Holding the first slot fixed gives the
    weak identity; both slots vary for shifted coercivity. *)
Theorem elliptic_energy_compact_uniform_limit (f g : nat -> X -> V)
    (p q : X -> V) (F G a : R) (b : nat -> R) :
  0<=F -> 0<=G ->
  (forall x, K x -> N (p x)<=F /\ N (q x)<=G) ->
  (forall i x, U x -> ~ K x -> g i x=0 /\ q x=0) ->
  E p q a -> (forall i, E (f i) (g i) (b i)) ->
  (forall e : R, 0<e -> exists J : nat, forall i, (J<=i)%N ->
    forall x, K x -> N (f i x-p x)<e /\ N (g i x-q x)<e) ->
  forall e : R, 0<e -> exists J : nat, forall i, (J<=i)%N -> `|b i-a|<e.
Proof.
move=> hF hG hB hOff ha hb hCont e he.
have hMass0 : 0<=mass.
  have h := measure_nonnegative hm K.
  by rewrite hMass lee_fin in h.
pose L := (M * (F+(G+1))+1) * mass.
have hL : 0<=L.
  have hPos : 0<=F+(G+1) by lra.
  have h0 : 0<=M * (F+(G+1))+1 by exact: addr_ge0 (mulr_ge0 hM hPos) ler01.
  exact: mulr_ge0 h0 hMass0.
pose δ := Order.min 1 (e/(L+1)).
have hL1 : 0<L+1 by lra.
have hδ : 0<δ by rewrite /δ lt_min ltr01 divr_gt0.
have hδ1 : δ<=1 by rewrite /δ ge_min lexx.
have hδ2 : δ<=e/(L+1) by rewrite /δ ge_min lexx orbT.
have [J hJ] := hCont δ hδ.
exists J=> i hi.
have hPO x : K x -> N (g i x)<=G+1 /\ N (p x)<=F /\
    N (f i x-p x)<=δ /\ N (g i x-q x)<=δ.
  move=> hx.
  have [hp hq] := hB x hx.
  have [hf hg] := hJ i hi x hx.
  split; last by repeat split; try exact: ltW.
  have hT := real_seminorm_triangle hN.1 (g i x-q x) (q x).
  rewrite subrK in hT.
  have hAdd := lerD (le_trans (ltW hg) hδ1) hq.
  rewrite (addrC 1 G) in hAdd.
  exact: le_trans hT hAdd.
have hBound := @elliptic_energy_uniform_error R X V N hN U K mu hm hK mass hMass
  A M hM hA (f i) (g i) p q (b i) a F (G+1) δ hδ hF (addr_ge0 hG ler01)
  hPO (hOff i) (hb i) ha.
have hEq : (M * (F+(G+1))+1)*δ * mass = L*δ by rewrite /L; ring.
rewrite hEq in hBound.
apply: le_lt_trans hBound _.
have hMeet := ler_wpM2l (ltW hL1) hδ2.
have hValue : (L+1) * (e/(L+1)) = e by rewrite mulrC divfK // gt_eqF.
rewrite hValue in hMeet.
rewrite mulrDl mul1r in hMeet.
lra.
Qed.
End EnergySeqLimit.
