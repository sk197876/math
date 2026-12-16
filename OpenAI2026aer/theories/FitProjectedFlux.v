(** OpenAI (2026), Lemma 7.1. Cancellation in the projected normal flux *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality FitEqual.
From OpenAI2026aer Require Import FitBalance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitProjectedFlux.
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
Variable J : finType.
Local Notation field := (J -> coeff).
Local Notation flow := (J -> 'I_m -> coeff).
Local Notation drift := (J -> J -> 'I_m -> coeff).
Local Notation F0 := (@aer_fit_admits R m).
Local Notation E := (@aer_fit_equal R m).
Local Notation S := (@aer_fit_system R m J).
Local Notation M := (m%:R : R).
Local Notation Y := (#|J|%:R : R).
Variable Z : drift.

Local Notation base := [the finType of 'I_m].
Local Notation row := ('I_m -> coeff).
Local Notation div u := (fun k => \sum_(i<m) d i (u i) k).
Variables (A : flow) (H : 'I_m -> row) (B S0 : flow).


(** Source for [aer_fit_flux_defect]: blueprint eq:ce:moment.
    The two terms contain no derivatives of the projected
    measure. At a tangent plane of the graph both vanish. *)
Definition aer_fit_flux_defect (r : J) (k : L) :=
  (\sum_h \sum_(i<m) mul (Z r h i) (S0 h i) k) -
  (\sum_(i<m) \sum_(j<m) mul (d j (A r i)) (H i j) k).
Local Notation defect := aer_fit_flux_defect.
Local Notation P := (@aer_fit_balance R m J Z).

Variable t : int.
Hypothesis ac : forall r i, F0 (`|t|+1) (A r i).
Hypothesis hc : forall i j, F0 (t+1) (H i j).
Hypothesis normal : forall r j k,
  S0 r j k = B r j k-(\sum_(i<m) mul (A r i) (H i j) k).

(** Source for [aer_fit_flux_row]: blueprint eq:ce:moment.
    Apply the product rule before summing over differentiated
    columns. The divergence of a row then factors out. *)
Lemma aer_fit_flux_row r i k :
  (\sum_(j<m) d j (mul (A r i) (H i j)) k) =
  (\sum_(j<m) mul (d j (A r i)) (H i j) k) +
  mul (A r i) (div (H i)) k.
Proof.
have [C1 ca] := ac r i.
have low : `|t| <= `|t|+1 by rewrite lerDl ler01.
have ca0 := aer_fit_wiener_order low (le_refl _) ca.
have [D dc] := choice (fun j => hc i j).
have dd j := aer_fit_differentiation_bound j (dc j).
rewrite (@aer_fit_multiply_finite R m base (fun j => d j (H i j)) D t
  (A r i) C1 ca0 dd) -big_split /=.
by apply: eq_bigr=> j _; rewrite (aer_fit_multiply_leibniz j ca (dc j)).
Qed.

(** Source for [aer_fit_flux_expand]: blueprint eq:ce:moment.
    Separate the divergence of the vertical rows and the
    corresponding horizontal correction. *)
Lemma aer_fit_flux_expand r :
  P S0 r = (fun k => div (B r) k -
    (\sum_(i<m) mul (A r i) (div (H i)) k) + defect r k).
Proof.
apply: funext=> k.
have sep j : d j (S0 r j) k = d j (B r j) k-
    (\sum_(i<m) d j (mul (A r i) (H i j)) k).
  by rewrite /d normal mulrBr mulr_sumr.
rewrite /P /defect.
under [in LHS]eq_bigr do rewrite sep.
rewrite sumrB [X in _-X+_]exchange_big.
under [in LHS]eq_bigr do rewrite aer_fit_flux_row.
by rewrite big_split /=; ring.
Qed.

(** Source for [aer_fit_flux_equation]: blueprint eq:ce:moment.
    Local stationarity kills all differentiated rows in the
    expansion. Only the algebraic defect remains. *)
Theorem aer_fit_flux_equation z :
  F0 `|t| z -> (forall r, F0 t (defect r)) ->
  (forall i, E t z (div (H i)) zero) ->
  (forall r, E t z (div (B r)) zero) ->
  forall r, E t z (P S0 r) (defect r).
Proof.
move=> zc bd horiz vert r.
have each i : E t z (mul (A r i) (div (H i))) zero.
  have [C1 ca] := ac r i.
  have low : `|t| <= `|t|+1 by rewrite lerDl ler01.
  have ca0 := aer_fit_wiener_order low (le_refl _) ca.
  have eq := aer_fit_equal_multiply zc (ex_intro _ _ ca0) (horiz i).
  by rewrite (aer_fit_multiply_zero ca0) in eq.
have combine := @aer_fit_equal_sum R m base t z (fun i => mul (A r i) (div (H i)))
  (fun _ => zero) zc each.
have nil : (\sum_(i<m) (0 : C)) = 0 by rewrite big1.
rewrite nil in combine.
have all := aer_fit_equal_subtract zc (vert r) combine.
have final := aer_fit_equal_add zc all (aer_fit_equal_refl z (bd r)).
rewrite aer_fit_flux_expand.
have same : (fun k => 0-0+defect r k) = defect r by apply: funext=> k; rewrite subrr add0r.
by rewrite same in final.
Qed.
End FitProjectedFlux.
