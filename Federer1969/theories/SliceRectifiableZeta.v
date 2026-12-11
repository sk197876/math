(** Federer (1969), 4.3.8, p. 444: the (m-n) vectorfield zeta of the
    statement,
      zeta(x) = xi(x) restricted <Y_1 ^ ... ^ Y_n, /\^n ap Df(x)>
                / ap J_n f(x)
    whenever Tan^m(H^m restricted W, x) is an m dimensional
    vectorspace associated with xi(x) and ap J_n f(x) > 0, and
    zeta(x) = 0 for all other x.  Here m = k + n.

    Representation choices.
    - <Y_1 ^ ... ^ Y_n, /\^n ap Df(x)> is the n-covector
      A_m_dual (ap Df(x)) Omega of R^nu, with Omega =
      map_slice_volume_form h2 n = DY_1 ^ ... ^ DY_n (4.3.1, p. 437),
      and ap Df(x) = slice_rectifiable_differential xi F x (a linear
      representative on R^nu, SliceRectifiableDifferential.v).
    - xi(x) restricted alpha is left_interior (1.5.1, p. 21); its
      degree (k+n)-n is identified with k by exterior_reindex.
    - "we identify xi(x) and zeta(x) with the corresponding m and m-n
      vectors of Tan^m(H^m restricted W, x)": both are kept as
      multivectors of R^nu; xi(x) lies in /\_m Tan by the hypothesis
      on xi, and zeta(x) in /\_(m-n) Tan by 4.3.8 (3).
    - ap J_n f(x) is a chosen number J with
      has_measure_approximate_jacobian (H^m restricted W) m n f x J
      (3.2.20, p. 256, and 3.2.22, p. 258, density dimension m,
      exterior degree n), and 0 if there is none; it is unique by
      partial_exterior_norm_unique.  The condition "ap J_n f(x) > 0"
      is read as 0 < J(x); it fails where f has no approximate
      Jacobian, so that zeta(x) = 0 there, as in Federer's "for all
      other x".
    - The vectorfield is defined on all of R^nu; it vanishes outside
      W, hence outside the compact K in U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureRestriction ExteriorGrading
  ExteriorHomogeneousProducts AlternatingForms AlternatingDual
  LeftInterior ModuleQuotient AssociatedSubspace PartialFunctionUP
  PartialFunctionBasic
  PartialFunctionSourceRestriction MeasureApproximateTangentUP
  MeasureApproximateDifferentialUP MeasureApproximateDifferentialUniqueness
  PartialExteriorNormUP MeasureApproximateJacobianUP
  CurrentRectifiableFieldUP MapSliceBallForm SliceRectifiableDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableZeta.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Variable xi:X->exterior_power X (k+n).
Variable F:X->Y.
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation HW:=(measure_restrict Hm W).
Local Notation fW:=(partial_function_source_restrict W
  (partial_function_total F)).
Local Notation Df x:=(hom_as_linear (slice_rectifiable_differential xi F x)).
Local Notation Omega:=(map_slice_volume_form h2 n).

(** Source for [slice_rectifiable_jacobian]: "ap J_n f(x)" in the
    definition of zeta, Federer 4.3.8, p. 444, with 3.2.20, p. 256,
    and 3.2.22, p. 258 (f = F|W, measure H^m restricted W, density
    dimension m = k+n, exterior degree n).  Definition: a chosen
    value of the approximate Jacobian, 0 where there is none (see the
    header for this representation choice). *)
Definition slice_rectifiable_jacobian (x:X):R:=
  xget 0 [set J|has_measure_approximate_jacobian HW (k+n) n fW x J].

(** Source for [slice_rectifiable_zeta_locus]: "whenever
    Tan^m(H^m restricted W, x) is an m dimensional vectorspace
    associated with xi(x) and ap J_n f(x) > 0", Federer 4.3.8,
    p. 444.  Definition: x is in W, xi(x) is simple, the approximate
    tangent cone is the subspace associated with xi(x) (which has
    dimension m since xi(x) is simple and nonzero, 1.6.1, p. 23), and
    0 < ap J_n f(x). *)
Definition slice_rectifiable_zeta_locus (x:X):Prop:=
  W x /\ simple (xi x) /\
  measure_approximate_tangent_cone hNX HW (k+n) x=
    [set v|FedererSimple.T (xi x) v] /\
  0<slice_rectifiable_jacobian x.

(** Source for [slice_rectifiable_zeta]: "zeta is the m-n vectorfield
    such that zeta(x) = xi(x) restricted <Y_1 ^ ... ^ Y_n, /\^n ap
    Df(x)>/ap J_n f(x) whenever ..., zeta(x) = 0 for all other x in
    U", Federer 4.3.8, p. 444.  Definition, with the degree
    (k+n)-n identified with k. *)
Definition slice_rectifiable_zeta (x:X):exterior_power X k:=
  if `[<slice_rectifiable_zeta_locus x>] then
    (slice_rectifiable_jacobian x)^-1 *: exterior_reindex (addnK n k)
      (left_interior h2 (leq_addl k n) (xi x) (A_m_dual (Df x) Omega))
  else 0.

Local Notation J:=slice_rectifiable_jacobian.
Local Notation zeta:=slice_rectifiable_zeta.

(** Source for [slice_rectifiable_zetaE]: the first case of the
    definition of zeta, Federer 4.3.8, p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_zetaE x:slice_rectifiable_zeta_locus x->
  zeta x=(J x)^-1 *: exterior_reindex (addnK n k)
    (left_interior h2 (leq_addl k n) (xi x) (A_m_dual (Df x) Omega)).
Proof. by move=>hx;rewrite /zeta asboolT. Qed.

(** Source for [slice_rectifiable_zeta_other]: "zeta(x) = 0 for all
    other x", Federer 4.3.8, p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_zeta_other x:~slice_rectifiable_zeta_locus x->
  zeta x=0.
Proof. by move=>hx;rewrite /zeta asboolF. Qed.

(** Source for [slice_rectifiable_zeta_nonzero_locus]: zeta(x) != 0
    only at the points of the first case of the definition, Federer
    4.3.8, p. 444, as used in (3), p. 445.  Supporting lemma. *)
Lemma slice_rectifiable_zeta_nonzero_locus x:zeta x!=0->
  slice_rectifiable_zeta_locus x.
Proof.
move=>hz;apply/not_notP=>hx.
by move:hz;rewrite slice_rectifiable_zeta_other // eqxx.
Qed.

(** Source for [slice_rectifiable_jacobian_spec]: ap J_n f(x) > 0
    presupposes that the approximate Jacobian exists, Federer 4.3.8,
    p. 444, with 3.2.20, p. 256.  Supporting lemma. *)
Lemma slice_rectifiable_jacobian_spec x:0<J x->
  has_measure_approximate_jacobian HW (k+n) n fW x (J x).
Proof.
move=>hJ;case:(pselect (exists j,
  has_measure_approximate_jacobian HW (k+n) n fW x j))=>[hex|hno].
- exact:(xgetPex 0 hex).
- by move:hJ;rewrite /J (xgetPN 0 (fun j hj=>hno (ex_intro _ j hj))) ltxx.
Qed.

(** Source for [slice_rectifiable_jacobian_graph]: on the locus of
    the first case of the definition of zeta, ap J_n f(x) is the norm
    of /\_n of the partial map ap Df(x) on Tan^m(H^m restricted W, x)
    = the space associated with xi(x), Federer 4.3.8, p. 444, with
    3.2.16, p. 253, and 3.2.20, p. 256.  Supporting lemma; proof
    detail supplied: every approximate differential agrees with the
    chosen representative Df(x) on the approximate tangent cone
    (measure_approximate_linear_maps_agree_on_cone). *)
Lemma slice_rectifiable_jacobian_graph x:slice_rectifiable_zeta_locus x->
  exists d:partial_function X Y,is_partial_exterior_norm n d (J x) /\
    forall v w,partial_function_graph d v w<->
      FedererSimple.T (xi x) v /\ Df x v=w.
Proof.
move=>[hW [hS [hTan hJ]]].
have [d [[hDiff hd] hNorm]]:=slice_rectifiable_jacobian_spec hJ.
have hHW:is_measure HW.
  exact:(measure_restrict_is_measure (hausdorff_measure_is_measure _ _)).
have hE:=slice_rectifiable_differential_spec hDiff.
exists d;split;first exact:hNorm.
move=>v w;split.
- move=>/(hd v w).1 [hv [D [hD <-]]].
  have hv':FedererSimple.T (xi x) v by move:hv;rewrite hTan.
  split;first exact:hv'.
  exact:(measure_approximate_linear_maps_agree_on_cone hNY hHW hE hD hv).
- move=>[hv <-];apply:(hd v _).2;split;first by rewrite hTan.
  by exists (slice_rectifiable_differential xi F x).
Qed.

End SliceRectifiableZeta.
