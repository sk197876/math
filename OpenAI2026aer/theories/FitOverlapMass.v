(** OpenAI (2026), Lemma 7.1. Removing the projected mass on an overlap *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitConjugate FitLaplacian FitResolvent FitStar FitAlgebraLaws FitIteration FitSecondOrder FitEllipticMap FitRealPart FitAssociative FitCommuting FitAbsorb.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitOverlapMass.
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
Local Notation star := (@aer_fit_conjugate R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation lap := (@aer_fit_laplacian R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation aug := (@aer_fit_augmented R m).
Local Notation inv := (@aer_fit_resolvent R m).
Local Notation idx := (option 'I_m).
Local Notation part := (@aer_fit_partial R m).
Local Notation half := (emb (1/2)).

Local Notation Re := (@aer_fit_real_part R m).
Local Notation sub a b := (fun k => a k-b k).
Local Notation add a b := (fun k => a k+b k).
Variable t : int.

Variables (z u a e : coeff) (Z U A B : R).
Hypotheses (zc : W `|t| z Z) (uc : W t u U)
  (ac : W `|t| a A) (ec : W `|t| e B)
  (inverse : mul z (mul a e) = z).


(** Source for [aer_fit_overlap_inverse]: blueprint eq:ce:overlap.
    The local reciprocal acts on any distribution of the
    specified negative order. *)
Lemma aer_fit_overlap_inverse d D :
  W t d D -> mul e (mul z (mul a d)) = mul z d.
Proof.
move=> dc.
have same : mul e (mul a d) = mul (mul a e) d.
  rewrite (aer_fit_multiply_commute (normr_ge0 _) ac ec).
  by apply: funext=> k; exact (aer_fit_multiply_associative ec ac dc k).
rewrite (aer_fit_multiply_interchange ec zc (aer_fit_multiply_bound ac dc)) same.
exact (aer_fit_absorb zc (aer_fit_multiply_smooth (normr_ge0 _) ac ec) inverse dc).
Qed.

(** Source for [aer_fit_overlap_mass]: blueprint eq:ce:overlap.
    The weak estimate for the height difference tested
    against the mass gives the same estimate without that
    mass, up to the product with the density error. *)
Theorem aer_fit_overlap_mass d D X Y :
  W `|t| d D -> W t (mul z (sub u a)) X ->
  W t (mul z (mul d u)) Y ->
  W t (mul z d) (B*(Y+D*X)).
Proof.
move=> dc near height.
have low := ler_norm t.
have a0 := aer_fit_wiener_order low (le_refl _) ac.
have d0 := aer_fit_wiener_order low (le_refl _) dc.
have first := aer_fit_multiply_bound dc near.
have second := aer_fit_wiener_subtract height first.
rewrite -(aer_fit_multiply_interchange zc dc (aer_fit_wiener_subtract uc a0))
  (aer_fit_multiply_subtract dc uc a0)
  (aer_fit_multiply_subtract zc (aer_fit_multiply_bound dc uc)
    (aer_fit_multiply_bound dc a0)) in second.
have same : sub (mul z (mul d u)) (sub (mul z (mul d u)) (mul z (mul d a))) =
    mul z (mul d a) by apply: funext=> k; ring.
rewrite same (aer_fit_multiply_commute (normr_ge0 _) dc ac) in second.
have done := aer_fit_multiply_bound ec second.
by rewrite (aer_fit_overlap_inverse d0) in done.
Qed.

(** Source for [aer_fit_overlap_replace]: blueprint eq:ce:overlap.
    For the second application it suffices to know a
    stronger estimate on a slightly larger region. *)
Theorem aer_fit_overlap_replace d g D K X Y :
  W `|t| d D -> W `|t| g K ->
  mul z d = mul z g -> W t (mul z (sub u a)) X ->
  W t (mul z (mul d u)) Y ->
  W t (mul z d) (B*(Y+K*X)).
Proof.
move=> dc gc eqn near height.
have swap h H (hc : W `|t| h H) :
    mul z (mul h u) = mul (mul z h) u.
  by apply: funext=> k; exact (aer_fit_multiply_associative zc hc uc k).
rewrite (swap _ _ dc) eqn -(swap _ _ gc) in height.
rewrite eqn; exact (aer_fit_overlap_mass gc near height).
Qed.
End FitOverlapMass.
