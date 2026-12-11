(** Federer (1969), 4.3.8, p. 444: the approximate differential
    ap Df(x) of f = F|W and the relation q o ap Dg(x) = ap Df(x),
    p o ap Dg(x) = 1 for g = G|W, G(x) = (x, F(x)) as in 4.3.7.

    Representation choice: Federer's ap Df(x) is a linear map on
    Tan^m(H^m restricted W, x) (3.2.16, p. 253).  We represent it by a
    linear map [slice_rectifiable_differential xi F x] on all of R^nu,
    chosen among the approximate differentials of f at x in the sense
    of [has_measure_approximate_differential] (differentials at x of
    maps agreeing with f on a set of full density); any two such maps
    agree on the approximate tangent cone
    (measure_approximate_linear_maps_agree_on_cone), and the choice is
    0 where f is not approximately differentiable.  Proof detail
    supplied: if D is an approximate differential of f at x, then
    [v |-> (v, D v)] is one of g at x, since G agrees with
    [y |-> (y, h y)] exactly where F agrees with h. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLinear NormDifferentialArithmetic NormSourceChart
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct HausdorffMeasure
  MeasureRestriction ExteriorGrading
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  MeasureApproximateDifferentialUP EuclideanBlockCoordinates
  EuclideanBlockLinear EuclideanBlockLinearMaps CurrentEuclideanLinearSmooth
  CurrentRectifiableFieldUP SliceGraphMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableDifferential.
Variable R:realType.
Variables N n m:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation Z:=(R_n R (N+n)).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R (N+n))).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) m).
Variable xi:X->exterior_power X m.
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation HW:=(measure_restrict Hm W).

(** Source for [slice_rectifiable_differential]: "ap Df(x)", f = F|W,
    in the definition of zeta in Federer 4.3.8, p. 444, with 3.2.16,
    p. 253.  Definition: a chosen linear representative on R^nu of the
    (H^m restricted W, m) approximate differential of f at x (0 if
    there is none); see the header for the representation choice. *)
Definition slice_rectifiable_differential (F:X->Y) (x:X):Hom X Y:=
  xget 0 [set D|has_measure_approximate_differential NY hNX HW m
    (partial_function_source_restrict W (partial_function_total F)) x D].

(** Source for [slice_rectifiable_differential_spec]: ap Df(x) exists
    wherever f is approximately differentiable, Federer 3.2.16, p. 253,
    as used in 4.3.8, p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_differential_spec (F:X->Y) x:
  measure_approximately_differentiable_at NY hNX HW m
    (partial_function_source_restrict W (partial_function_total F)) x->
  has_measure_approximate_differential NY hNX HW m
    (partial_function_source_restrict W (partial_function_total F)) x
    (slice_rectifiable_differential F x).
Proof. by move=>[D hD];apply:xgetPex;exists D. Qed.

(** Source for [slice_rectifiable_graph_hom]: the linear map
    [v |-> (v, D v)] of R^nu into R^nu x R^n, which is ap Dg(x) for
    D = ap Df(x) by "q o ap Dg(x) = ap Df(x) and p o ap Dg(x) = 1",
    Federer 4.3.8, p. 444.  Definition (block identification of
    4.3.7, p. 443). *)
Definition slice_rectifiable_graph_hom (D:Hom X Y):Hom X Z:=
  @euclidean_first_injection_map R N n+
  hom_comp (@euclidean_last_injection_map R N n) D.

(** Source for [slice_rectifiable_join_split]: (a, b) = (a, 0) +
    (0, b) in R^nu x R^n, the block identification used for G and g
    in Federer 4.3.7, p. 443, and 4.3.8, p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_join_split (a:X) (b:Y):
  euclidean_block_join (a,b)=@euclidean_first_injection_map R N n a+
    @euclidean_last_injection_map R N n b.
Proof.
rewrite /euclidean_first_injection_map /euclidean_last_injection_map /=.
rewrite /euclidean_first_injection /euclidean_last_injection.
apply/ffunP=>i;rewrite [in RHS]ffunE;case:(split_ordP i)=>j ->.
- by rewrite !euclidean_block_join_left /= ffunE addr0.
- by rewrite !euclidean_block_join_right /= ffunE add0r.
Qed.

(** Source for [slice_rectifiable_graph_homE]: the value (v, D v),
    Federer 4.3.8, p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_graph_homE (D:Hom X Y) v:
  slice_rectifiable_graph_hom D v=@slice_graph_map R N n D v.
Proof.
rewrite /slice_rectifiable_graph_hom hom_addE hom_compE /slice_graph_map.
by rewrite slice_rectifiable_join_split.
Qed.

(** Source for [slice_rectifiable_graph_differential]: "p o ap Dg(x)
    = 1 and q o ap Dg(x) = ap Df(x)", Federer 4.3.8, p. 444, for
    g = G|W.  Supporting lemma (proof detail supplied, see the
    header): an approximate differential D of f gives the
    approximate differential [v |-> (v, D v)] of g. *)
Lemma slice_rectifiable_graph_differential (F:X->Y) x (D:Hom X Y):
  has_measure_approximate_differential NY hNX HW m
    (partial_function_source_restrict W (partial_function_total F)) x D->
  has_measure_approximate_differential NZ hNX HW m
    (partial_function_source_restrict W
      (partial_function_total (@slice_graph_map R N n F))) x
    (slice_rectifiable_graph_hom D).
Proof.
move=>[V [h [hD hDensity]]].
exists V, (@slice_graph_map R N n h);split;last first.
  set A:=partial_function_agreement _ _.
  set B:=partial_function_agreement _ _ in hDensity.
  suff->:A=B by [].
  apply/seteqP;split=>y [z [hz hz']];move:hz hz'.
  - rewrite !partial_function_source_restrict_graph /=.
    move=>[hW hG] [hV hH];exists (F y);split=>//;split=>//.
    rewrite -hH in hG.
    have:=congr1 (@euclidean_last_block R N n) hG.
    by rewrite !slice_graph_last.
  - rewrite !partial_function_source_restrict_graph /=.
    move=>[hW hF] [hV hH];exists (@slice_graph_map R N n F y).
    split;split=>//.
    have e1:F y=z:=hF;have e2:h y=z:=hH.
    by change (@slice_graph_map R N n h y=@slice_graph_map R N n F y);
      rewrite /slice_graph_map e1 e2.
have hFun:@slice_graph_map R N n h=
    (fun y=>@euclidean_first_injection_map R N n y+
      @euclidean_last_injection_map R N n (h y)).
  by apply:funext=>y;rewrite /slice_graph_map slice_rectifiable_join_split.
rewrite hFun /slice_rectifiable_graph_hom.
have hN:=inner_norm_real_norm (@euclidean_inner_productP R N).
have hNn:=inner_norm_real_norm (@euclidean_inner_productP R n).
have hNZ:=inner_norm_real_norm (@euclidean_inner_productP R (N+n)).
apply:norm_differential_add;first [exact:hNZ|
  (apply:(norm_differential_linear_postcompose hN hNn hNZ hD);
    exact:current_euclidean_linear_bounded)|
  (apply:norm_differential_linear;first [exact:hN|exact:hNZ|
    exact:(norm_differential_interior hD)|
    exact:current_euclidean_linear_bounded])].
Qed.
End SliceRectifiableDifferential.
