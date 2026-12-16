(** OpenAI (2026), Lemma 7.1. Fourier coefficients of the inverse metric *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitIdentity FitMatrixInverse FitGramFormula.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMetric.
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
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation cst := (@aer_fit_constant R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation matrix p q := ('I_p -> 'I_q -> coeff).
Local Notation plus a b := (fun i j k => a i j k+b i j k).
Local Notation sub a b := (fun i j k => a i j k-b i j k).
Local Notation tr a := (fun i j => a j i).
Local Notation MB := (@aer_fit_matrix_bound R m).
Local Notation ev := (@aer_fit_matrix_value R m).
Local Notation mm := (@aer_fit_matrix_product R m).
Local Notation Id := (@aer_fit_matrix_unit R m).
Variables (l : nat) (t : int).
Local Notation slope := ('I_l -> 'I_m -> coeff).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation gram A := (1%:M+A^T *m A).
Local Notation unit := (1%:M : 'M[C]_m).


(** Source for [aer_fit_metric]: blueprint ce:fit.
    Record the coefficient bounds and the pointwise inverse
    identity. The parameter is a bound for the slope. *)
Definition aer_fit_metric (a : slope) (G : base) (A : R) :=
  [ /\ MB t G 2,
    MB t (sub G (@Id m)) (m%:R*(l%:R*(A*A)*2)) &
    forall x, gram (ev a x) *m ev G x = unit ].

Hypothesis tp : 0 <= t.

(** Source for [aer_fit_matrix_transfer]: blueprint ce:fit.
    A pointwise identity of absolutely convergent matrix
    series transfers a quantitative bound. *)
Lemma aer_fit_matrix_transfer p q (a b : matrix p q) A B :
  MB t a A -> MB t b B -> (forall x, ev a x = ev b x) -> MB t a B.
Proof.
move=> ac bc agree i j.
have same : a i j = b i j.
  apply: (aer_fit_equal_coefficients tp (ac i j) (bc i j))=> x _.
  by have := congr1 (fun F : 'M[C]_(p,q) => F i j) (agree x); rewrite !mxE.
by rewrite same; exact (bc i j).
Qed.

(** Source for [aer_fit_metric_exists]: blueprint ce:fit.
    The metric is a small perturbation of the identity.
    Evaluate the fixed point equation at each point. *)
Theorem aer_fit_metric_exists (a : slope) A :
  MB t a A -> m%:R*(l%:R*(A*A)) <= 1/2 ->
  exists G, aer_fit_metric a G A.
Proof.
move=> ac small.
have atc : MB t (tr a) A by move=> i j; exact (ac _ _).
pose g := mm (tr a) a.
have gc := aer_fit_matrix_product_bound tp atc ac.
have [G [one two same]] := aer_fit_matrix_inverse_exists tp gc small.
exists G; split=> // x.
have ic := @aer_fit_matrix_unit_bound R m t m.
have full := aer_fit_matrix_product_bound tp gc one.
have eqn := congr1 (fun f => ev f x) same.
rewrite (aer_fit_matrix_subtract tp x ic full)
  aer_fit_matrix_unit_value (aer_fit_matrix_product_value tp x gc one)
  (aer_fit_matrix_product_value tp x atc ac)
  (@aer_fit_matrix_transpose R m l m a x) in eqn.
by rewrite mulmxDl mul1mx [X in X+_ = _]eqn subrK.
Qed.

(** Source for [aer_fit_metric_difference]: blueprint ce:fit.
    The difference of the inverse metrics is bounded by the
    size of the slopes times the difference of the slopes. *)
Theorem aer_fit_metric_difference (a b : slope) (G H : base) A D :
  MB t a A -> MB t b A -> aer_fit_metric a G A -> aer_fit_metric b H A ->
  MB t (sub a b) D ->
  MB t (sub G H)
    (m%:R*(m%:R*(2*(l%:R*(A*D)+l%:R*(D*A)))*2)).
Proof.
move=> ac bc [gc _ ga] [hc _ hb] diff.
have atc : MB t (tr a) A by move=> i j; exact (ac _ _).
have dtc : MB t (tr (sub a b)) D by move=> i j; exact (diff _ _).
have left := aer_fit_matrix_product_bound tp atc diff.
have right := aer_fit_matrix_product_bound tp dtc bc.
pose h := plus (mm (tr a) (sub a b)) (mm (tr (sub a b)) b).
have cap : MB t h (l%:R*(A*D)+l%:R*(D*A)).
  by move=> i j; exact (aer_fit_wiener_add (left i j) (right i j)).
have one := aer_fit_matrix_product_bound tp gc cap.
have two := aer_fit_matrix_product_bound tp one hc.
have low : MB t (sub H G) (2+2)
  by move=> i j; exact (aer_fit_wiener_subtract (hc i j) (gc i j)).
have same (x : E) : ev (sub H G) x = ev (mm (mm G h) H) x.
  rewrite (aer_fit_matrix_subtract tp x hc gc)
    (aer_fit_matrix_product_value tp x one hc)
    (aer_fit_matrix_product_value tp x gc cap) /h
    (aer_fit_matrix_add tp x left right)
    (aer_fit_matrix_product_value tp x atc diff)
    (aer_fit_matrix_product_value tp x dtc bc)
    (@aer_fit_matrix_transpose R m l m a x)
    (@aer_fit_matrix_transpose R m l m (sub a b) x) (aer_fit_matrix_subtract tp x ac bc).
  by rewrite -opprB (aer_fit_inverse_increment (ga x) (hb x)) opprK.
have bound := aer_fit_matrix_transfer low two same.
move=> i j.
have neg : (fun k => G i j k-H i j k) = (fun k => -(H i j k-G i j k))
  by apply: funext=> k; rewrite opprB.
by rewrite neg; exact (aer_fit_wiener_negate (bound i j)).
Qed.
End FitMetric.
