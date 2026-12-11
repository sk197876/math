(** Federer (1969), 5.2.4, pp. 537–538, continuity of the differential
    lengths used for the pointwise and integrated Taylor bounds. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets topology num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom InnerProductUP InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormMetricContinuity RealMetricBackground NormBoundedLinearTopology
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  SignedSquareRootUP SignedSquareRootSealed SignedSquareRootContinuity
  SobolevHilbertDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.

(** Source for [sobolev_hilbert_differential_length_nonnegative]: the
    nonnegativity of each derivative length inside the ball integrals
    in Federer 5.2.4, p. 538. *)
Lemma sobolev_hilbert_differential_length_nonnegative (R : realType)
    (X Y Z : lmodType R) (C : Y -> Y -> R) (hC : is_inner_product C)
    m i (e : 'I_m -> X) (ev : {ffun 'I_i -> X} -> Hom Z Y) (z : Z) :
  0 <= sobolev_hilbert_differential_length hC e ev z.
Proof. exact: sqrtr_ge0. Qed.

(** Source for [sobolev_hilbert_differential_length_continuous]: the
    lengths of the differential fields in Federer 5.2.4, pp. 537–538,
    vary continuously wherever the fields themselves do. The finite
    orthonormal-word expression uses bounded evaluations and the
    continuity of the nonnegative square root. *)
Lemma sobolev_hilbert_differential_length_continuous (R : realType)
    (X Y Z : lmodType R) (NX : X -> R) (hNX : is_real_norm NX)
    (C : Y -> Y -> R) (hC : is_inner_product C)
    m i (e : 'I_m -> X) (ev : {ffun 'I_i -> X} -> Hom Z Y)
    (NZ : Z -> R) (hZ : is_continuous_multilinear_space NX (inner_norm hC) ev NZ) :
  let hNZ := continuous_multilinear_norm_is_norm (inner_norm_real_norm hC) hZ in
  continuous (fun z : real_norm_metric_space hNZ =>
    (sobolev_hilbert_differential_length hC e ev z : real_line_metric R)).
Proof.
move=> hNZ.
pose hNY := inner_norm_real_norm hC.
pose T := [the topologicalType of real_norm_metric_space hNZ].
pose V := [the topologicalType of real_norm_metric_space hNY].
pose S := [the topologicalType of real_line_metric R].
pose F (s : {ffun 'I_i -> 'I_m}) (z : T) : S := inner_norm hC (ev [ffun j => e (s j)] z).
have hF s : continuous (F s).
  pose J := ev [ffun j => e (s j)].
  have hJ : continuous (fun z : T => (J z : V)).
    exact: (@norm_bounded_linear_continuous R Z Y NZ (inner_norm hC)
      hNZ hNY J (continuous_multilinear_evaluation_bounded hNX hZ _)).
  move=> z.
  exact: (@continuous_comp T V S _ _ z (hJ z)
    (@real_norm_metric_norm_continuous R Y _ hNY (J z))).
pose Q (z : T) : S := (i`!)%:R^-1 * \sum_(s : {ffun 'I_i -> 'I_m}) (F s z)^+2.
have hSquare s : continuous (fun z : T => ((F s z)^+2 : S)).
  have hEq : (fun z : T => ((F s z)^+2 : S)) =
      (fun z : T => (F s z * F s z : S)).
    by apply: funext=> z; rewrite expr2.
  rewrite hEq=> z.
  exact: (@continuousM R T _ _ z (hF s z) (hF s z)).
have hSum : continuous (fun z : T => (\sum_(s : {ffun 'I_i -> 'I_m}) (F s z)^+2 : S)).
  apply: continuous_big; first exact: add_continuous.
  by move=> s _; apply: hSquare.
have hQ : continuous Q.
  move=>z; apply: (@continuousM R T); first exact: cst_continuous.
  exact: hSum z.
have hPos z : 0 <= Q z.
  rewrite /Q; apply: mulr_ge0; first by rewrite invr_ge0 ler0n.
  by apply: sumr_ge0=> s _; exact: sqr_ge0.
have hEq : (fun z : T => (sobolev_hilbert_differential_length hC e ev z : S)) =
    (fun z : T => (SignedSquareRoot.value (Q z) : S)).
  apply: funext=> z; exact: esym (signed_square_root_nonnegative (SignedSquareRoot.laws R) (hPos z)).
rewrite hEq=>z; exact: continuous_comp (hQ z) (@signed_root_continuous R _).
Qed.
