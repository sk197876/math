(** OpenAI (2026), Lemma 7.1. Writing the comparison operator as a second-order system *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitLaplacian FitIteration FitSecondOrder
  FitGraphJets FitEllipticMap.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitGraphOperator.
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
Local Notation field := ('I_l -> coeff).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation S := (@aer_fit_system R m 'I_l).
Local Notation diff a b := (fun j k => a j k-b j k).
Local Notation A := (@aer_fit_slope R m l).
Local Notation D := (@aer_fit_hessian R m l).
Local Notation labels := ([the finType of (('I_m * 'I_m)+('I_m * 'I_l))%type]).
Local Notation idx := (option 'I_m).
Local Notation part := (@aer_fit_partial R m).
Local Notation lap := (@aer_fit_laplacian R m).
Local Notation Zero := (fun (_ : 'I_l) (_ : L) => (0:C)).


(** Source for [aer_fit_graph_source]: blueprint ce:fit.
    Only the first derivatives couple different components. *)
Definition aer_fit_graph_source (j : 'I_l) (r : labels) :=
  if r is inr p then p.2 else j.

(** Source for [aer_fit_graph_first]: blueprint ce:fit.
    The second index of a horizontal pair acts first on
    the Hessian term. *)
Definition aer_fit_graph_first (_ : 'I_l) (r : labels) :=
  match r with inl p => Some p.2 | inr p => Some p.1 end.

(** Source for [aer_fit_graph_second]: blueprint ce:fit.
    A term of the drift has just one derivative. *)
Definition aer_fit_graph_second (_ : 'I_l) (r : labels) : idx :=
  if r is inl p then Some p.1 else None.

Local Notation source := aer_fit_graph_source.
Local Notation first := aer_fit_graph_first.
Local Notation second := aer_fit_graph_second.
Local Notation row f j r := (part (first j r) (part (second j r) (f (source j r)))).

(** Source for [aer_fit_graph_coefficient]: blueprint ce:fit.
    Use the comparison formula with the negative sign in
    the drift term. *)
Definition aer_fit_graph_coefficient (G : base) (B : 'I_l -> slope)
    (j : 'I_l) (r : labels) : coeff :=
  match r with
  | inl p => G p.1 p.2
  | inr p => fun k => -B j p.2 p.1 k
  end.
Local Notation coeffs := aer_fit_graph_coefficient.

(** Source for [aer_fit_graph_operator]: blueprint ce:fit.
    In the principal coefficient subtract the identity,
    since the Laplacian is already present. *)
Definition aer_fit_graph_operator (G : base) (B : 'I_l -> slope) :=
  @aer_fit_elliptic R m 'I_l labels source first second
    (coeffs (sub G (@Id m)) B).

(** Source for [aer_fit_graph_coefficient_bound]: blueprint ce:fit.
    A common estimate for the two groups of coefficients
    also controls their union. *)
Lemma aer_fit_graph_coefficient_bound G B M :
  MB t G M -> (forall j, MB t (B j) M) ->
  forall j r, W t (coeffs G B j r) M.
Proof.
move=> gc bc j [p|p] /=.
- exact (gc _ _).
exact (aer_fit_wiener_negate (bc _ _ _)).
Qed.

(** Source for [aer_fit_graph_coefficient_subtract]: blueprint ce:fit.
    The assembly of a second-order system respects differences. *)
Lemma aer_fit_graph_coefficient_subtract G H B Y j r :
  (fun k => coeffs G B j r k-coeffs H Y j r k) =
  coeffs (sub G H) (fun i => sub (B i) (Y i)) j r.
Proof.
by apply: funext=> k; case: r=> p //=; rewrite opprB opprK addrC.
Qed.

(** Source for [aer_fit_graph_rows]: blueprint ce:fit.
    The values of the matrix contractions are traces in
    the horizontal variables. *)
Lemma aer_fit_graph_rows G B f j x :
  (forall i h, V (fun k => -B j i h k) x = -V (B j i h) x) ->
  (\sum_(r : labels) V (coeffs G B j r) x*V (row f j r) x) =
    \tr (ev G x *m ev (D f j) x)-\tr ((ev (B j) x)^T *m ev (A f) x).
Proof.
move=> neg; rewrite big_sumType /= /mxtrace.
congr (_+_).
- under [in RHS]eq_bigr do rewrite mxE.
  by rewrite [in RHS]pair_bigA; apply: eq_bigr=> -[i h] _ /=; rewrite !mxE.
under [in RHS]eq_bigr do rewrite mxE.
rewrite [in RHS]pair_bigA -sumrN; apply: eq_bigr=> -[i h] _ /=.
by rewrite !mxE neg mulNr.
Qed.

(** Source for [aer_fit_trace_laplacian]: blueprint ce:fit.
    The Hessian trace represents the Laplacian. *)
Lemma aer_fit_trace_laplacian f M j x :
  0 <= t -> S (t+2) f M ->
  V (lap (f j)) x = \tr (ev (D f j) x).
Proof.
move=> tp fc.
have each i := @aer_fit_hessian_bound R m l t f M j fc i i.
rewrite /lap (@aer_fit_value_sum R m t tp [the finType of 'I_m]
  (fun i => D f j i i) (fun _ => M) x each).
by apply: eq_bigr=> i _; rewrite mxE.
Qed.
End FitGraphOperator.
