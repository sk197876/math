(** OpenAI (2026), Lemma 2.2, blueprint lt:curvedvariation.
    Continuity of the tangential tests on the base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import TensorUP Hom Bilinear InnerProductUP InnerProductLaws
  HomInner InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness NormDifferentialUP NormRegularity.
From Federer Require Import EuclideanHomCompositionBound FiniteInnerPairingMeasurable
  TopologicalProductMaps HomSpaceTopology InnerNormedTopology RealMetricBackground
  MetricSubsetBackground EuclideanHomOperator NormClassOneUP FiniteCoordinates
  EuclideanSubmanifoldUP TangentConeUP.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardProjectionContinuity AllardFiniteTangentProjector.
From OpenAI2026aer Require Import TubeTilt BorelJacobian LiftBlocks ShapeTrace
  ChartLocal CountIntegral TiltBlock.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VariationContinuity.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation X := (inner_metric_space hB).
Local Notation basis := (@coordinate_basisP R n).
Local Notation iota := (@coordinate_basis R n).
Local Notation hIP := (hom_inner_productP hB hB basis).
Local Notation HN := (inner_metric_space hIP).
Local Notation IP := (hom_inner hB hB basis).
Local Notation line := (real_line_metric R).

(** Source for [aer_operator_continuous]: blueprint lt:curvedvariation,
    following item:lt:cv:scaled. Use Federer (1969), 1.7.9, p. 35. *)
Lemma aer_operator_continuous : continuous (fun F : HN => (ON F : line)).
Proof.
move=> F A ha.
have [eps he ball] := proj1 (metricType_numDomainType.nbhs_mdistP (ON F : line) _) ha.
have near := hom_space_operator_ball_nbhs F he.
apply: (filterS _ near)=> G hg.
apply: ball; change (is_true (`|ON F - ON G| < eps)).
apply: (@le_lt_trans _ _ (ON (G-F)))=> //.
have up : ON G <= ON F + ON (G-F) := hom_operator_norm_sub_bound hB hB basis F G.
have low : ON F <= ON G + ON (G-F).
  rewrite /euclidean_operator_norm (hom_operator_norm_distC _ _ _ G F).
  exact: hom_operator_norm_sub_bound.
rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Source for [aer_pair_continuous]: blueprint lt:curvedvariation,
    paragraph preceding eq:lt:cv:stationary. *)
Lemma aer_pair_continuous (Z : topologicalType) (f g : Z -> HN) :
  continuous f -> continuous g -> continuous (fun z => (IP (f z) (g z) : line)).
Proof.
move=> cf cg z.
have hfg := topological_pair_continuous cf cg.
exact (continuous_comp (hfg z)
  (@inner_pairing_joint_continuous R H IP hIP (f z,g z))).
Qed.
Variable S : set X.
Variables (f : E -> E) (F : E -> H).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation G := (projection_grassmann R n m).

(** Source for [aer_horizontal_test]: blueprint lt:curvedvariation,
    definition of G. *)
Definition aer_horizontal_test (y : E) :=
  hom_comp (tau y) (hom_comp (F y) (tau y)).

(** Source for [aer_tilt_test]: blueprint lt:curvedvariation,
    item:lt:cv:main. Write the pairing without requiring a
    membership proof for each point of the base. *)
Definition aer_tilt_test (y : E) (T : G) :=
  IP (hom_comp (tau y) (hom_comp (Id - set_val T) (tau y)))
    (aer_horizontal_test y).

Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (field : is_norm_class_one_field N N setT f F).
Variables (Z : topologicalType) (p : Z -> X).
Hypotheses (cp : continuous p) (into : forall z, S (p z)).

(** Source for [aer_horizontal_continuous]: blueprint lt:curvedvariation,
    paragraph preceding eq:lt:cv:stationary. *)
Lemma aer_horizontal_continuous :
  continuous (fun z => (aer_horizontal_test (p z) : HN)).
Proof.
have ct := @aer_tangent_continuous R n m S Z p surface cp into.
have cf : continuous (fun z => (F (p z) : HN)).
  move=> z; exact (continuous_comp (@cp z)
    (@aer_differential_continuous_at R n setT f F field openT (p z) I)).
exact (hom_comp_continuous_param ct (hom_comp_continuous_param cf ct)).
Qed.

(** Source for [aer_divergence_continuous]: blueprint lt:curvedvariation,
    paragraph preceding eq:lt:cv:stationary. *)
Lemma aer_divergence_continuous :
  continuous (fun z => (IP (F (p z)) (tau (p z)) : line)).
Proof.
have ct := @aer_tangent_continuous R n m S Z p surface cp into.
apply: (aer_pair_continuous _ ct)=> z.
exact (continuous_comp (@cp z)
  (@aer_differential_continuous_at R n setT f F field openT (p z) I)).
Qed.

(** Source for [aer_tilt_test_continuous]: blueprint lt:curvedvariation,
    paragraph following item:lt:cv:scaled. *)
Theorem aer_tilt_test_continuous (T : Z -> G) :
  continuous (fun z => (set_val (T z) : HN)) ->
  continuous (fun z => (aer_tilt_test (p z) (T z) : line)).
Proof.
move=> ct.
have cs := @aer_tangent_continuous R n m S Z p surface cp into.
have ci : continuous (fun _ : Z => (Id : HN)) by move=> z; exact: cvg_cst.
have cn := inner_metric_continuousB ci ct.
exact (aer_pair_continuous (hom_comp_continuous_param cs (hom_comp_continuous_param cn cs))
  aer_horizontal_continuous).
Qed.
Variable K : set X.
Hypotheses (ck : compact K) (off : forall y, S y -> ~ K y -> f y = 0).

(** Source for [aer_horizontal_off]: blueprint lt:curvedvariation,
    paragraph preceding eq:lt:cv:stationary. *)
Lemma aer_horizontal_off y :
  S y -> ~ K y -> aer_horizontal_test y = 0.
Proof.
move=> sy out; apply: hom_ext=> v.
by rewrite /aer_horizontal_test !hom_compE
  (@aer_base_derivative_off R m n S K f F surface ck field off y sy out v)
  (lin0 (hom_linear _)).
Qed.

(** Source for [aer_tilt_test_off]: blueprint lt:curvedvariation,
    paragraph following item:lt:cv:scaled. *)
Lemma aer_tilt_test_off y T :
  S y -> ~ K y -> aer_tilt_test y T = 0.
Proof.
move=> sy out.
by rewrite /aer_tilt_test (aer_horizontal_off sy out) (bil0r (inner_bilinear hIP)).
Qed.
End VariationContinuity.
