(** OpenAI (2026), Lemma 7.1. Correcting a real approximate solution *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitConjugate FitLaplacian FitResolvent FitStar FitIteration FitNeumann FitRealIteration.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitCorrection.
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
Variables (J : Type) (t : int).
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Local Notation half := (1/2:R).
Local Notation null := (fun _ : J => zero).
Local Notation sub a b := (fun j k => a j k-b j k).
Local Notation conjf a := (fun j => star (a j)).
Variables (b : coeff) (B eps U : R).
Local Notation H := ((1+m%:R)^+2*(1+B)+1).
Local Notation price := (2*(H*U)).
Local Notation real := (@aer_fit_real_system R m J).
Hypotheses (unit : b 0 = 1) (realb : star b = b)
  (bb : W t b B) (small : H*eps <= 1/2) (up : 0 <= U).
Variable F0 : field -> field.
Hypotheses (initial : S t (F0 null) U)
  (lip : forall f g M, S (t+2) f price -> S (t+2) g price ->
    S (t+2) (sub f g) M ->
    S t (fun j k => F0 f j k-F0 g j k-lap (sub f g j) k) (eps*M))
  (preserve : forall f, S (t+2) f price -> real f -> real (F0 f)).


(** Source for [aer_fit_correction]: blueprint ce:fit.
    Solve with the augmented Laplacian on a ball whose radius
    is proportional to the residual. On the working ball the
    correcting bump vanishes. *)
Theorem aer_fit_correction :
  exists w, [ /\ S (t+2) w price, real w &
    forall j k, F0 w j k = -(w j 0*b k) ].
Proof.
pose G (f : field) := fun j k => lap (f j) k-F0 f j k.
pose T (f : field) := fun j => inv b (G f j).
have hp : 0 <= H.
  apply: addr_ge0; last exact: ler01.
  exact (mulr_ge0 (sqr_ge0 _) (addr_ge0 ler01 (aer_fit_wiener_nonnegative bb))).
have cost := mulr_ge0 (ler0n R 2) (mulr_ge0 hp up).
have init : S (t+2) (T null) (price/2).
  move=> j; rewrite /T [2*(H*U)]mulrC mulfK ?pnatr_eq0 //.
  have same : G null j = (fun k => -F0 null j k).
    by apply: funext=> k; rewrite /G aer_fit_laplacian_multiplier mulr0 oppr0 sub0r.
  rewrite same; exact (aer_fit_resolvent_bound bb (aer_fit_wiener_negate (initial j))).
have step f g M (fc : S (t+2) f price) (gc : S (t+2) g price)
    (diff : S (t+2) (sub f g) M) : S (t+2) (sub (T f) (T g)) (M/2).
  move=> j.
  have mp := aer_fit_wiener_nonnegative (diff j).
  have same : (fun k => G f j k-G g j k) =
      (fun k => -(F0 f j k-F0 g j k-lap (sub f g j) k)).
    by apply: funext=> k; rewrite /G !aer_fit_laplacian_multiplier; ring.
  rewrite /T (@aer_fit_resolvent_linear R m b unit) same.
  have low := aer_fit_resolvent_bound bb (aer_fit_wiener_negate
    (@lip f g M fc gc diff j)).
  apply: (aer_fit_wiener_order (le_refl _) _ low).
  have le := ler_wpM2r mp small.
  by rewrite mulrA [M/2]mulrC; rewrite div1r in le.
have stays f (fc : S (t+2) f price) (fixed : real f) : real (T f).
  move=> j; rewrite /T (aer_fit_star_resolvent _ unit realb)
    /G aer_fit_star_subtract aer_fit_star_laplacian (fixed j).
  by rewrite (@preserve f fc fixed j).
have [w [wc rw fixed]] := @aer_fit_real_fixed_point R m J (t+2) T price
  cost init step stays.
exists w; split=> // j k.
have solves := @aer_fit_resolvent_right R m b unit (G w j).
have same : inv b (G w j) = w j := congr1 (fun z => z j) fixed.
rewrite same in solves.
have eqn : lap (w j) k+w j 0*b k = lap (w j) k-F0 w j k :=
  congr1 (fun z => z k) solves.
have hit := congr1 (fun z => -lap (w j) k+z) eqn.
by rewrite !addKr in hit; rewrite hit opprK.
Qed.
End FitCorrection.
