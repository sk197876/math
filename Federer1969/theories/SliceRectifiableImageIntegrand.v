(** Federer (1969), 4.3.8, p. 444: the integrand of 4.1.30 for
    g = G|W in the proof of 4.3.8 (1),
      <[/\_m ap Dg] xi, k o g>,
    equals <(/\_m E_x) xi(x), k(G(x))> for H^m almost all x, where
    E_x(v) = (v, ap Df(x) v) (SliceRectifiableDifferential.v).
    Proof detail supplied: ap Dg(x) exists at H^m almost all points
    of W for both locally Lipschitzian maps F and G
    (current_rectifiable_differential_image_conull_domain, from
    3.2.19); the exterior power of the partial map ap Dg(x) is that
    of any linear map agreeing with it on Tan^m(H^m restricted W, x)
    (partial_exterior_map_model_value), and E_x is such a map by
    "q o ap Dg(x) = ap Df(x) and p o ap Dg(x) = 1" and the uniqueness
    of approximate differentials on the approximate tangent cone. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct HausdorffMeasure MeasureUP MeasureRestriction
  ExteriorGrading AlternatingForms AlternatingPairing ExteriorMaps
  PartialFunctionUP
  PartialFunctionBasic
  PartialFunctionSourceRestriction MeasureApproximateDifferentialUP
  MeasureApproximateDifferentialUniqueness MeasureAlmostUP MeasureAlmostBasic
  LipschitzUP SmoothCompactSet SummableRealFunctionUP
  PartialExteriorMapUP PartialExteriorMapSealed PartialExteriorMapModel
  CurrentRectifiableFieldUP CurrentRectifiableDifferentialImageUP
  CurrentRectifiableDifferentialImageSealed
  CurrentRectifiableDifferentialImageDomain CurrentRectifiablePairedIntegrands
  EuclideanBlockLinearMaps SliceGraphMaps SimpleVectors
  SliceRectifiableAlgebra
  SliceRectifiableDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableImageIntegrand.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n m:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation Z:=(R_n R (N+n)).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R (N+n))).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNZ:=(inner_norm_real_norm (@euclidean_inner_productP R (N+n))).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X m.
Hypothesis hXi:@is_current_rectifiable_field R h2 N m U K xi.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation HW:=(measure_restrict Hm W).
Local Notation G:=(@slice_graph_map R N n F).
Local Notation fW:=(partial_function_source_restrict W
  (partial_function_total F)).
Local Notation E x:=(hom_as_linear (slice_rectifiable_graph_hom
  (slice_rectifiable_differential xi F x))).

(** Source for [slice_rectifiable_image_value]: "[/\_m ap Dg] xi" with
    "q o ap Dg(x) = ap Df(x) and p o ap Dg(x) = 1", Federer 4.3.8,
    p. 444: the value of the 4.1.30 coefficient at a point of W where
    f is approximately differentiable is (/\_m E_x) xi(x).
    Supporting lemma. *)
Lemma slice_rectifiable_image_value x v:
  W x->measure_approximately_differentiable_at NY hNX HW m fW x->
  partial_function_graph
    (@CurrentRectifiableDifferentialImage.value R N (N+n) m W G xi) x v->
  v=exterior_power_map (E x) m (xi x).
Proof.
move=>hW hDiff hv.
have:=(@CurrentRectifiableDifferentialImage.laws R N (N+n) m W G xi x v).1 hv.
case=>[[hn _]|[d [hLin [_ [hd hval]]]]];first by [].
have hHW:is_measure HW.
  exact:(measure_restrict_is_measure (hausdorff_measure_is_measure _ _)).
have hE:=slice_rectifiable_graph_differential
  (slice_rectifiable_differential_spec hDiff).
apply:esym;apply:(partial_exterior_map_model_value _ hval).
move=>u w /(hd.2 u w) [hTan [D [hD <-]]].
exact:(measure_approximate_linear_maps_agree_on_cone hNZ hHW hE hD hTan).
Qed.

(** Source for [slice_rectifiable_action_integrand_almost]: the
    integrand "<[/\_m ap Dg] xi, [q^# phi ^ p^# psi] o g>" of the
    proof of Federer 4.3.8 (1), p. 444, from 4.1.30, p. 388, agrees
    H^m almost everywhere with x |-> <(/\_m E_x) xi(x), k(G(x))>, for
    any m-form field k.  Supporting lemma. *)
Lemma slice_rectifiable_action_integrand_almost (k:Z->A_m Z R^o m):
  measure_almost_equal Hm
    (@current_rectifiable_action_integrand R N (N+n) m W G xi k)
    (real_total_integrand (fun x=>
      pairing (exterior_power_map (E x) m (xi x)) (k (G x)))).
Proof.
have hm:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) m.
have hGD:=@current_rectifiable_differential_image_conull_domain R h2 N (N+n)
  m U hU K xi G hXi (@slice_graph_lipschitz R N n U hU F hF).
have hFD:=@current_rectifiable_differential_image_conull_domain R h2 N n
  m U hU K xi F hXi hF.
apply:(measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_and hm hGD hFD)).
move=>x [[v hv] [w hw]].
exists (pairing v (k (G x)))%:E;split.
  by apply/current_rectifiable_action_integrand_graph;exists v.
apply/real_total_integrand_graph;congr (_%:E).
have[hW|hW]:=pselect (W x).
  have hDiff:measure_approximately_differentiable_at NY hNX HW m fW x.
    have:=(@CurrentRectifiableDifferentialImage.laws R N n m W F xi x w).1 hw.
    by case=>[[hn _]|[d [_ [_ [hd _]]]]];[|exact:hd.1].
  by rewrite (slice_rectifiable_image_value hW hDiff hv).
have:=(@CurrentRectifiableDifferentialImage.laws R N (N+n) m W G xi x v).1 hv.
case=>[[_ ->]|[d [_ [hW' _]]]];last by [].
have->:xi x=0 by case:(eqVneq (xi x) 0)=>// hx;case:(hW hx).
by rewrite linear0.
Qed.

(** Source for [slice_rectifiable_action_integrand_interior]: the
    display in the proof of Federer 4.3.8 (1), p. 444,
    "int_W <[/\_m ap Dg] xi, [q^# phi ^ p^# psi] o g> dH^m =
    int_W <xi, [/\^n ap Df](phi o f) ^ psi> dH^m", at the level of
    integrands: if k(G(x)) = q^* a(x) ^ p^* b(x), then the 4.1.30
    integrand is H^m almost everywhere <xi(x) rf (ap Df(x))^* a(x),
    b(x)> (1.5.1, p. 21).  Supporting lemma; P and Q are the linear
    maps p and q of 4.3.7, p. 443. *)
Lemma slice_rectifiable_action_integrand_interior (hnm:(n<=m)%N)
    (P:Hom Z X) (Q:Hom Z Y) (a:X->A_m Y R^o n) (b:X->A_m X R^o (m-n))
    (k:Z->A_m Z R^o m):
  (forall z,P z=@euclidean_first_block R N n z)->
  (forall z,Q z=@euclidean_last_block R N n z)->
  (forall x,k (G x)=form_reindex (subnKC hnm) (form_wedge h2
    (scalar_bilinear R) (A_m_dual (hom_as_linear Q) (a x))
    (A_m_dual (hom_as_linear P) (b x))))->
  measure_almost_equal Hm
    (@current_rectifiable_action_integrand R N (N+n) m W G xi k)
    (real_total_integrand (fun x=>pairing (left_interior h2 hnm (xi x)
      (A_m_dual (hom_as_linear (slice_rectifiable_differential xi F x))
        (a x))) (b x))).
Proof.
move=>hP hQ hk.
have->:(fun x=>pairing (left_interior h2 hnm (xi x)
    (A_m_dual (hom_as_linear (slice_rectifiable_differential xi F x))
      (a x))) (b x))=
  (fun x=>pairing (exterior_power_map (E x) m (xi x)) (k (G x))).
  apply:funext=>x;rewrite hk;apply:esym;apply:slice_rectifiable_graph_pairing.
  - move=>v;transitivity (Q (slice_rectifiable_graph_hom
      (slice_rectifiable_differential xi F x) v));first by [].
    by rewrite hQ slice_rectifiable_graph_homE slice_graph_last.
  - move=>v;transitivity (P (slice_rectifiable_graph_hom
      (slice_rectifiable_differential xi F x) v));first by [].
    by rewrite hP slice_rectifiable_graph_homE slice_graph_first.
exact:slice_rectifiable_action_integrand_almost.
Qed.
End SliceRectifiableImageIntegrand.
