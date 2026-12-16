(** Simon (1983), Section 7, pp. 42–43. In a regular chart,
    the pullback of a tangent field is the chart differential
    applied to its coordinate vector field. Differentiate this
    identity by the chain and product rules. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanHomOperator
  HomSpaceTopology NormDifferentialUP NormDifferentialLocal NormDifferentialChain NormDifferentialDirectional
  NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartTangentDifferential.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation F := (R_n R n).
Local Notation H := (Hom E F).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation N k := (inner_norm (IP k)).
Local Notation hN k := (inner_norm_real_norm (IP k)).
Local Notation O := (@euclidean_operator_norm R m n).
Local Notation hO := (@euclidean_operator_norm_is_norm R m n).
Local Notation ev := (fun (T : H) (u : E) => T u).

Theorem simon_7_1_tangent_field_chart_differential (A : set E) (B : set F)
    (f : E -> F) (J : E -> H) (g : F -> F) (u : E -> E) (x : E)
    (K : Hom E H) (D : Hom F F) (M : Hom E E) :
  (forall z, A z -> B (f z)) ->
  (forall z, A z -> g (f z) = J z (u z)) ->
  has_norm_differential (N m) (N n) A f x (J x) ->
  has_norm_differential (N m) O A J x K ->
  has_norm_differential (N n) (N n) B g (f x) D ->
  has_norm_differential (N m) (N m) A u x M ->
  (forall v w, K v w = K w v) ->
  forall v, D (J x v) = J x (M v) + K (u x) v.
Proof.
move=> f_B value diff_f diff_J diff_g diff_u symmetric v.
have chain := @norm_differential_chain R E F F (N m) (N n) (N n) (hN m) (hN n) (hN n)
  A B f g x (J x) D diff_f diff_g.
have sub z : A z -> A z /\ B (f z) by move=> Az; split; [exact: Az | exact: f_B].
have left := @norm_differential_restrict R E F (N m) (N n) _ A _ x _
  sub (norm_differential_interior diff_f) chain.
have bilinear_ev : bilinear ev.
  split; last by move=> T; exact: hom_linear.
  by move=> w c T S; rewrite hom_addE hom_scaleE.
have bound (T : H) w : N n (T w) <= 1 * (O T * N m w).
  rewrite mul1r.
  exact: (@hom_operator_norm_bound R E F _ _ (IP m) (IP n) m
    (@coordinate_basis R m) (@coordinate_basisP R m) T w).
have product := @norm_differential_bilinear_product R E H E F
  (N m) O (N m) (N n) (hN m) hO (hN m) (hN n) ev bilinear_ev 1 A J u x K M
  ler01 bound diff_J diff_u.
have agrees := @norm_differential_domain_agreement R E F (N m) (N n) (hN m) A
  (fun z => g (f z)) (fun z => J z (u z)) x _ value left.
have same := @norm_differential_unique R E F (N m) (N n) (hN m) (hN n) A
  _ x _ _ agrees product.
have at_v := congr1 (fun T : H => T v) same.
change (hom_comp D (J x) v = K v (u x) + J x (M v)) in at_v.
by rewrite hom_compE (symmetric v) addrC in at_v.
Qed.

End ChartTangentDifferential.
