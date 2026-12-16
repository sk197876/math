(** OpenAI (2026), Lemma 7.1. The flux of the smooth density *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality FitEqual FitMomentOperator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSmallFlux.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation idx := (option 'I_m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation add a b := (fun k => a k+b k).
Local Notation sub a b := (fun k => a k-b k).
Local Notation sq z := (mul z z).
Local Notation E := (@aer_fit_equal R m).
Local Notation M := (m%:R : R).
Local Notation base := ('I_m -> 'I_m -> coeff).
Variables (t : int) (a u z w : coeff) (G H : base).
Local Notation flux := (@aer_fit_moment_flux R m G).
Local Notation div i k := (\sum_(j<m) d j (H i j) k).
Local Notation error0 := (mul w (sub u a)).
Local Notation bad i j := (sub (mul (G i j) u) (H i j)).
Local Notation err i j := (sub (bad i j) (mul (G i j) error0)).
Variables A B U Z K L0 : R.
Hypotheses (ac : W (t+1) a A) (uc : W (t+1) u U)
  (gc : forall i j, W `|t+1| (G i j) B)
  (zc : W (`|t|+1) z Z) (wc : W `|t+1| w K)
  (inside : mul z w = z)
  (small : W (t+1) error0 L0).


(** Source for [aer_fit_smoothed_tensor]: blueprint ce:fit.
    Before differentiating, combine the block error with
    the weak error in the smooth replacement of the mass. *)
Lemma aer_fit_smoothed_tensor i j :
  E (t+1) z (mul (G i j) a) (add (H i j) (err i j)).
Proof.
have hi : `|t+1| <= `|t|+1 by have := ler_normD t 1; rewrite normr1.
have z1 := aer_fit_wiener_order hi (le_refl _) zc.
have near : E (t+1) z (sub u a) error0.
  split; [by exists (U+A); apply: aer_fit_wiener_subtract|by exists L0|].
  by rewrite (aer_fit_absorb z1 wc inside (aer_fit_wiener_subtract uc ac)).
have old := aer_fit_equal_multiply (ex_intro _ _ z1) (ex_intro _ _ (gc i j)) near.
have term := aer_fit_multiply_bound (gc i j) uc.
have both := aer_fit_equal_subtract (ex_intro _ _ z1)
  (aer_fit_equal_refl z (ex_intro _ _ term)) old.
rewrite (aer_fit_multiply_subtract (gc i j) uc ac) in both.
have one : sub (mul (G i j) u) (sub (mul (G i j) u) (mul (G i j) a)) =
    mul (G i j) a by apply: funext=> k; rewrite opprB addrCA subrr addr0.
have two : sub (mul (G i j) u) (mul (G i j) error0) = add (H i j) (err i j).
  by apply: funext=> k; rewrite [RHS]addrA [H i j k+_]addrC subrK.
by rewrite one two in both.
Qed.

(** Source for [aer_fit_smoothed_flux]: blueprint ce:fit.
    The divergence of the original horizontal block vanishes
    by stationarity. Only the differentiated error remains
    on the smaller cut-off. *)
Theorem aer_fit_smoothed_flux P0 :
  (forall i j, W (t+1) (bad i j) P0) ->
  (forall i, E t z (fun k => div i k) zero) ->
  forall i, W t (mul (sq z) (flux a i)) (Z*Z*(M*(P0+B*L0))).
Proof.
move=> gap station i.
have low : `|t| <= `|t|+1 by rewrite lerDl ler01.
have z0 := aer_fit_wiener_order low (le_refl _) zc.
have z2 := aer_fit_multiply_smooth (normr_ge0 _) z0 z0.
have terms j := aer_fit_equal_derivative j (ex_intro _ _ zc) (aer_fit_smoothed_tensor i j).
have [_ _ same] := @aer_fit_equal_sum R m [the finType of 'I_m] t (sq z)
  (fun j => d j (mul (G i j) a)) (fun j => d j (add (H i j) (err i j)))
  (ex_intro _ _ z2) terms.
have errc j := aer_fit_wiener_subtract (gap i j) (aer_fit_multiply_bound (gc i j) small).
have diff j := @aer_fit_differentiation_bound R m t j _ _ (errc j).
have bound := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] t
  (fun j => d j (err i j)) _ diff.
rewrite card_ord in bound.
pose rest := fun k => \sum_(j<m) d j (err i j) k.
have sum0 : (fun k => \sum_(j<m) d j (add (H i j) (err i j)) k) =
    (fun k => div i k+rest k).
  apply: funext=> k; rewrite /rest -big_split /=.
  by apply: eq_bigr=> j _; rewrite aer_fit_differentiate_add.
have [[D1 dc] _ vanish] := aer_fit_equal_square (ex_intro _ _ z0) (station i).
rewrite (@aer_fit_multiply_zero R m t _ _ z2) in vanish.
rewrite /flux same sum0 (aer_fit_multiply_add z2 dc bound) vanish.
have first : (fun k => 0+mul (sq z) rest k) = mul (sq z) rest
  by apply: funext=> k; rewrite add0r.
by rewrite first; exact (aer_fit_multiply_bound z2 bound).
Qed.
End FitSmallFlux.
