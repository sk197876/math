(** OpenAI (2026), Lemma 7.1. The interior estimate for a second-order system *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitLeibniz FitSecondOrder FitCommuting FitProductRule FitRepeatedRule FitRows FitSystemTerms
  FitCommutator FitLevel FitSystemPower FitBootstrap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSystemInterior.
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
Local Notation D := (@aer_fit_partial R m).
Local Notation dc := (@aer_fit_on_cutoff R m).
Local Notation U := (@aer_fit_first_commutator R m).
Local Notation V := (@aer_fit_second_commutator R m).
Variables (J : Type) (I : finType).
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Variables (source : J -> I -> J) (p q : J -> I -> idx) (c : J -> I -> coeff).
Local Notation P := (@aer_fit_second_order R m J I source p q c).
Local Notation rows := (@aer_fit_rows R m J I c).
Variable b : coeff.
Local Notation B := (@aer_fit_cut_system R m J b).
Local Notation G := (@aer_fit_system_first R m J I source p q c b).
Local Notation H := (@aer_fit_system_second R m J I source p q c b).
Local Notation mix := (@aer_fit_combination R m J).
Local Notation pairs := aer_fit_pairs.
Variables (s : int) (d0 : nat) (T : int) (eps K : R).
Local Notation high := (`|s|+d0%:Z+4).
Hypotheses (bottom : `|s|+2 <= T) (smooth : forall j r, W T (c j r) eps)
  (bc : W high b K).
Local Notation level n := (s+(n:nat)%:Z).
Variable C0 : R.
Local Notation cost := (@aer_fit_interior_cost R C0 d0).
Hypotheses (top : level d0-2 <= T) (cp : 0 <= C0) (ck : K <= C0)
  (first_price : #|I|%:R*eps*(3*K) <= C0)
  (second_price : #|I|%:R*eps*(2*K*K) <= C0)
  (gain : forall n, (n < d0)%N -> forall f A D, 0 <= A -> 0 <= D ->
    S (level n) f A -> S (level n-1) (P f) D -> S (level n+1) f (C0*(A+D))).

(** Source for [aer_fit_system_interior]: blueprint eq:ce:inverse.
    The local equation is expressed by the vanishing of the
    residual multiplied by one cut-off. The output contains
    the requested power of this cut-off. The constant is uniform
    over systems obeying the given bounds. *)
Theorem aer_fit_system_interior a M :
  0 <= M -> S s a M -> (forall j k, B (P a) j k = 0) ->
  0 <= cost.1 /\ S (level d0) (iter d0 B a) (cost.1*M).
Proof.
move=> mp ac homogeneous.
have bounds n (nd : (n < d0)%N) := aer_fit_level_full s (ltnW nd).
have cut n (nd : (n < d0)%N) f A (fc : S (level n) f A) :
    S (level n) (B f) (C0*A).
  have [lo _ _] := bounds n nd.
  have price : `|level n| <= high by apply: le_trans _ lo; rewrite lerDl.
  have le := aer_fit_cut_system_bound (aer_fit_wiener_order price (le_refl _) bc) fc.
  move=> j; exact (aer_fit_wiener_order (le_refl _)
    (ler_wpM2r (aer_fit_wiener_nonnegative (fc j)) ck) (le j)).
have one n (nd : (n < d0)%N) f A (fc : S (level n) f A) :
    S (level n-1) (G f) (C0*A).
  have [_ lo _] := bounds n nd.
  have [cap _] := @aer_fit_level_gain s d0 T bottom top n nd.
  have [cc bb] := @aer_fit_system_price R m J I c b s d0 T eps K smooth bc
    (level n-1) cap lo.
  have full : S (level n-1+1) f A by rewrite subrK.
  have le := @aer_fit_system_first_bound R m J I source p q c b
    (level n-1) eps K cc bb _ _ full.
  move=> j; apply: (aer_fit_wiener_order (le_refl _) _ (le j)).
  rewrite mulrA; exact (ler_wpM2r (aer_fit_wiener_nonnegative (fc j)) first_price).
have two n (nd : n = 0%N \/ (n.+1 < d0)%N) f A (fc : S (level n) f A) :
    S (level n) (H f) (C0*A).
  have nd0 : (n <= d0)%N.
    by case: nd=> [->|lt]; [exact: leq0n|exact (ltnW (ltnW lt))].
  have [lo _ _] := @aer_fit_level_full s d0 n nd0.
  have cap := @aer_fit_level_previous s d0 T bottom top n nd.
  have [cc bb] := @aer_fit_system_price R m J I c b s d0 T eps K smooth bc
    (level n) cap lo.
  have le := @aer_fit_system_second_bound R m J I source p q c b
    (level n) eps K cc bb _ _ fc.
  move=> j; apply: (aer_fit_wiener_order (le_refl _) _ (le j)).
  rewrite mulrA; exact (ler_wpM2r (aer_fit_wiener_nonnegative (fc j)) second_price).
have [positive est] := @aer_fit_interior R m J P B G H s d0 C0 cp cut one two gain.
split; first exact positive.
apply: (est a M mp ac).
exact (@aer_fit_system_power R m J I source p q c b s d0 T eps K bottom smooth bc
  a M ac homogeneous).
Qed.
End FitSystemInterior.
