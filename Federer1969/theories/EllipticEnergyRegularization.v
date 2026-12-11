(** Federer (1969), 5.2.3, p. 536: the energy in the weak
    identity and shifted coercivity is continuous under uniform
    approximation of compactly supported tests and their gradients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import RealNormUP Bilinear SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureBasic MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralComparison
  SummableRealFunctionUP SummableRealArithmetic RealTotalCharacteristicBounds
  RealSubsetIntegralGraph TotalScalarCutoff EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UniformEnergy.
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
Local Notation B := (fun x => elliptic_form_value (A x)).
Local Notation E := (fun (f g : X -> V) (a : R) =>
  is_measure_subset_integral mu U (real_total_integrand (fun x => B x (f x) (g x))) a%:E).
Variable M : R.
Hypothesis hM : 0 <= M.
Hypothesis hA : forall x, U x ->
  (symmetric_operator_norm hN.1 (fun r : R^o => (`|r|)%R) (A x) <= M%:E)%E.

(** Source for [elliptic_energy_uniform_error]: the compact
    approximation in Federer 5.2.3, p. 536. Fixing the
    first field gives the linear estimate, and allowing
    it to vary gives the quadratic estimate. *)
Theorem elliptic_energy_uniform_error (f g p q : X -> V) (a b F G eps : R) :
  0 < eps -> 0 <= F -> 0 <= G ->
  (forall x, K x -> N (g x) <= G /\ N (p x) <= F /\
    N (f x-p x) <= eps /\ N (g x-q x) <= eps) ->
  (forall x, U x -> ~ K x -> g x = 0 /\ q x = 0) ->
  E f g a -> E p q b -> `|a-b| <= (M*(F+G)+1)*eps*mass.
Proof.
move=> heps hF hG hNorm hOff hI hJ.
pose s (x : X) := B x (f x) (g x).
pose t (x : X) := B x (p x) (q x).
pose u (x : X) := total_scalar_cutoff U s x-total_scalar_cutoff U t x.
have hCut j z := (@real_subset_integral_total R X mu U j (total_scalar_cutoff U j) z%:E
  (fun x hx => total_scalar_cutoff_on j hx) (fun x hx => total_scalar_cutoff_off j hx)).1.
have hU : is_measure_integral mu (real_total_integrand u) (a-b)%:E :=
  real_total_integral_subtract hm (@hCut s a hI) (@hCut t b hJ).
pose C := (M*(F+G)+1)*eps.
have hLead : 0 <= M*(F+G) := mulr_ge0 hM (addr_ge0 hF hG).
have hC : 0 < C by rewrite /C; apply: mulr_gt0 heps; lra.
have hP (x : X) : K x -> `|u x| <= C.
  move=> hx; case: (pselect (U x))=> hy.
  - rewrite /u !total_scalar_cutoff_on // /s /t.
    have hBil := (elliptic_form_symmetric_bilinear (A x)).1.
    have hDiff : B x (f x) (g x) - B x (p x) (q x) =
        B x (f x-p x) (g x) + B x (p x) (g x-q x).
      rewrite (bilBl hBil) (bilBr hBil); ring.
    rewrite hDiff; apply: le_trans (ler_normD _ _) _.
    have [hg [hp [hf hq]]] := hNorm x hx.
    have hOne := @elliptic_form_value_bound R V N hN (A x) M (@hA x hy) (f x-p x) (g x).
    have hTwo := @elliptic_form_value_bound R V N hN (A x) M (@hA x hy) (p x) (g x-q x).
    have hL := ler_pM (mulr_ge0 hM (real_seminorm_nonnegative hN.1 _))
      (real_seminorm_nonnegative hN.1 _) (ler_wpM2l hM hf) hg.
    have hR := ler_pM (mulr_ge0 hM (real_seminorm_nonnegative hN.1 _))
      (real_seminorm_nonnegative hN.1 _) (ler_wpM2l hM hp) hq.
    apply: le_trans (lerD (le_trans hOne hL) (le_trans hTwo hR)) _.
    rewrite /C; nra.
  by rewrite /u !total_scalar_cutoff_off // subrr normr0; exact: ltW hC.
have hOff0 x : ~ K x -> u x = 0.
  move=> hx; case: (pselect (U x))=> hy.
  - have [hg hq] := hOff x hy hx.
    by rewrite /u !total_scalar_cutoff_on // /s /t hg hq
      !(bil0r (elliptic_form_symmetric_bilinear (A x)).1) subrr.
  by rewrite /u !total_scalar_cutoff_off // subrr.
have hUpper := @real_total_integral_supported_upper_bound R X mu hm K u
  (a-b)%:E C hK hC hU (fun x hx => le_trans (ler_norm _) (hP x hx)) hOff0.
have hNeg0 := real_total_integral_scale hm (-1) hU.
have hNegEq : (fun x => -1 * u x) = (fun x => -u x).
  by apply: funext=> x; rewrite mulN1r.
rewrite mulN1r hNegEq in hNeg0.
have hNegBound x : K x -> -u x <= C.
  move=> hx; apply: le_trans (ler_norm _) _.
  by rewrite normrN; exact: hP x hx.
have hNegOff x : ~ K x -> -u x = 0.
  by move=> hx; rewrite (hOff0 x hx) oppr0.
have hLower := @real_total_integral_supported_upper_bound R X mu hm K (fun x => -u x)
  (-(a-b))%:E C hK hC hNeg0 hNegBound hNegOff.
rewrite hMass -EFinM lee_fin in hUpper hLower.
change (is_true (`|a-b|<=C*mass)).
apply/ler_normlP; split; [exact hLower|exact hUpper].
Qed.
End UniformEnergy.
