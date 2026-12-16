(** OpenAI (2026), Lemma 7.1. Products of localised one-dimensional exponentials *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitCircleWeight FitGrid.
From Federer Require Import GrassmannAbbreviations RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitPhase FitSumExistence FitSum FitSynthesis
  FitTensor FitProductLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
From OpenAI2026aer Require Import FitCharacter FitShiftCutoff.

Section FitBox.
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

Local Notation G := (@aer_fit_grid m).
Local Notation W := (@aer_fit_wiener R m).
Local Notation W1 := (@aer_fit_circle_weight R).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_phase R).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation abs := (@aer_fit_absolute R _ CR N).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mode := (fun (k : int) (x : R) => P (k%:~R*x)).
Local Notation circle a := (@aer_fit_synthesis R _ R a mode).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation value := (@aer_fit_function R m).

(** Source for [aer_fit_wave]: blueprint eq:ce:inverse.
    Allow any real frequency for a local exponential. *)
Definition aer_fit_wave (a x : E) := P (\sum_(i<m) a i*x i).
Local Notation wave := aer_fit_wave.

(** Source for [aer_fit_wave_factor]: blueprint eq:ce:inverse.
    Factor the exponential over the coordinates. *)
Lemma aer_fit_wave_factor a x :
  wave a x = \prod_(i<m) P (a i*x i).
Proof.
rewrite /wave; elim/big_ind2: _=> [|b c z y bc zy|i _] //.
- exact: aer_fit_phase_zero.
by rewrite aer_fit_phase_add bc zy.
Qed.

(** Source for [aer_fit_box]: blueprint eq:ce:inverse.
    On a box with closure inside the fundamental cube,
    take a product of cutoffs with the prescribed transition
    width. All frequencies of coordinate size at most one
    give a common weighted bound. *)
Theorem aer_fit_box (c : E) (r w : R) (d : nat) :
  0 < r -> 0 < w -> (forall i, `|c i|+r+w < pi) ->
  exists (v : E -> C) M, [/\ 0 < M,
    (forall x, N (v x) <= 1),
    (forall x : E, (forall i, `|x i-c i| <= r) -> v x = 1),
    (forall (x : E) i, r+w <= `|x i-c i| -> v x = 0) &
    forall a : E, (forall i, `|a i| <= 1) -> exists b,
      W d%:Z b M /\ forall x, aer_fit_cube x -> value b x = v x*wave a x].
Proof.
move=> rp wp room.
have [u fixed] := choice (fun i : 'I_m => @aer_fit_shift_cutoff R
  (c i) r w d rp wp (room i)).
have [D0 facts] := choice fixed.
pose D := 1+ \sum_(i<m) D0 i.
have pos i : 0 < D0 i by have [ok _ _ _ _] := facts i.
have nn : 0 <= \sum_(i<m) D0 i
  by apply: sumr_ge0=> i _; exact (ltW (pos i)).
have dp : 0 < D by rewrite /D; lra.
have cap i : D0 i <= D.
  rewrite /D (bigD1 i) //=.
  have rest : 0 <= \sum_(j<m | j != i) D0 j
    by apply: sumr_ge0=> j _; exact (ltW (pos j)).
  by lra.
pose v (x : E) := \prod_(i<m) u i (x i).
exists v, (D^+m); split; first exact (exprn_gt0 m dp).
- move=> x.
  have same : N (v x) = \prod_(i<m) N (u i (x i)).
    rewrite /v; elim/big_ind2: _=> [|b e f g be fg|i _] //.
    - by rewrite -[1](@rmorph1 _ _ emb) complex_modulus_real normr1.
    by rewrite complex_modulus_mul be fg.
  rewrite same.
  have cap0 : 0 <= (\prod_(i<m) N (u i (x i))) <= 1.
    elim/big_ind: _=> [|a b /andP[ap ax] /andP[bp bx]|i _].
    - by rewrite ler01 lexx.
    - apply/andP; split; first exact (mulr_ge0 ap bp).
      by apply: le_trans (ler_wpM2r bp ax) _; rewrite mul1r.
    have [_ le _ _ _] := facts i.
    by rewrite complex_modulus_ge0 le.
  exact (andP cap0).2.
- move=> x hit; apply: big1=> i _.
  have [_ _ inner _ _] := facts i; exact (inner _ (hit i)).
- move=> x i tail.
  have [_ _ _ outer _] := facts i.
  by rewrite /v (bigD1 i) //= (outer _ tail) mul0r.
move=> a small.
have avail i : exists b, W1 d b D /\
    forall y, `|y| < pi -> circle b y = u i y*P (a i*y).
  have [_ _ _ _ expand] := facts i.
  have [b [bound agree]] := expand (a i) (small i).
  exists b; split=> // A; exact (le_trans (bound A) (cap i)).
have [b select] := choice avail.
have bd i := (select i).1.
exists (aer_fit_tensor b); split.
- exact (@aer_fit_tensor_bound R m b d D bd).
move=> x hit.
rewrite (@aer_fit_function_product R m b d D x bd) /v aer_fit_wave_factor -big_split /=.
by apply: eq_bigr=> i _; exact ((select i).2 _ (hit i)).
Qed.
End FitBox.
