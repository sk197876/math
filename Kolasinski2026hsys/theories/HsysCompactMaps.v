(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.2 (mr:push), first sentences: for d a positive integer and W a
    finite dimensional Euclidean space, K(R^d, W) is the space of
    continuous maps of R^d into W with compact support, and the linear
    functionals T : K(R^d, W) -> R considered there. As in Federer 2.5.12,
    p. 103, and 4.1.5, p. 349, a functional on K(R^d, W) is a real valued
    function T on all maps R^d -> W which is additive and homogeneous on
    K(R^d, W); its values off K(R^d, W) play no role. The space
    K(R^d, W) is Federer's [compact_continuous_vector_fields]
    (CompactContinuousVectorFields.v), with R^d carrying the topology of
    its Euclidean norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness FunctionLatticeUP
  CompactSupportFunctionUP VectorDaniellHypotheses
  CompactContinuousVectorFields CompactContinuousVectorSpace
  CompactContinuousVectorModule.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactMaps.
Variable R : realType.
Variable d : nat.
Local Notation X := (R_n R d).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation NT := (real_norm_metric_space hN).
Variable W : lmodType R.
Variable NW : W -> R.
Hypothesis hNW : is_real_norm NW.

(** Source for [hsys_compact_maps]: Kolasiński (2026), 3.2, the space
    K(R^d, W) of continuous maps of R^d into W with compact support;
    Federer 4.1.5, p. 349 ([compact_continuous_vector_fields]). *)
Definition hsys_compact_maps : set (X -> W) :=
  @compact_continuous_vector_fields R NT W NW hNW.

(** Source for [hsys_compact_linear]: Kolasiński (2026), 3.2, "a linear
    functional T : K(R^d, W) -> R": additivity and homogeneity on
    K(R^d, W), as in Federer 2.5.12(5), p. 103. *)
Record hsys_compact_linear (T : (X -> W) -> R) : Prop := {
  (** Source for [hsys_compact_linear_add]: additivity of T on
      K(R^d, W), Kolasiński (2026), 3.2. *)
  hsys_compact_linear_add : forall w v, hsys_compact_maps w ->
    hsys_compact_maps v -> T (fun x => w x + v x) = T w + T v;
  (** Source for [hsys_compact_linear_scale]: homogeneity of T on
      K(R^d, W), Kolasiński (2026), 3.2. *)
  hsys_compact_linear_scale : forall c w, hsys_compact_maps w ->
    T (fun x => c *: w x) = c * T w
}.

(** Source for [hsys_compact_maps_space]: K(R^d, W) is a vector space of
    maps, Federer 2.5.12(4), p. 103, and 4.1.5, p. 349
    ([compact_continuous_vector_space]). *)
Lemma hsys_compact_maps_space : is_vector_function_space hsys_compact_maps.
Proof. exact: (@compact_continuous_vector_space R NT W NW hNW). Qed.

(** Source for [hsys_compact_maps_module]: the clauses of Federer
    2.5.12(4), p. 103, for K(R^d) and K(R^d, W), Federer 4.1.5, p. 349
    ([compact_continuous_vector_lattice_module]). *)
Lemma hsys_compact_maps_module :
  is_vector_lattice_module hNW
    (@compactly_supported_continuous_functions R NT) hsys_compact_maps.
Proof. exact: (@compact_continuous_vector_lattice_module R NT W NW hNW). Qed.

(** Source for [hsys_compact_maps_zero]: the zero map belongs to
    K(R^d, W), Federer 2.5.12(4), p. 103. *)
Lemma hsys_compact_maps_zero : hsys_compact_maps (fun _ => 0).
Proof. exact: (vector_function_space_zero hsys_compact_maps_space). Qed.

(** Source for [hsys_compact_maps_scale]: K(R^d, W) is closed under real
    multiples, Federer 2.5.12(4), p. 103. *)
Lemma hsys_compact_maps_scale (c : R) (w : X -> W) :
  hsys_compact_maps w -> hsys_compact_maps (fun x => c *: w x).
Proof. exact: (vector_function_space_scale hsys_compact_maps_space). Qed.

(** Source for [hsys_compact_linear_zero]: T(0) = 0 for a linear
    functional T on K(R^d, W), Kolasiński (2026), 3.2. *)
Lemma hsys_compact_linear_zero (T : (X -> W) -> R) :
  hsys_compact_linear T -> T (fun _ => 0) = 0.
Proof.
move=> hT.
have e := hsys_compact_linear_scale hT 0 hsys_compact_maps_zero.
by rewrite mul0r in e; rewrite -e; congr T; apply: funext => x; rewrite scale0r.
Qed.

(** Source for [hsys_compact_linear_opp]: T(-w) = -T(w) for a linear
    functional T on K(R^d, W), Kolasiński (2026), 3.2. *)
Lemma hsys_compact_linear_opp (T : (X -> W) -> R) (w : X -> W) :
  hsys_compact_linear T -> hsys_compact_maps w -> T (fun x => - w x) = - T w.
Proof.
move=> hT hw.
have e := hsys_compact_linear_scale hT (-1) hw.
rewrite mulN1r in e; rewrite -e; congr T; apply: funext => x.
by rewrite scaleN1r.
Qed.

End CompactMaps.
