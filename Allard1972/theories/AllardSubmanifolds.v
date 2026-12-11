(** Allard (1972), 2.5, printed p. 422; blueprint labels al:2.5 and
    new:charts (first part). A chart consists of an open ambient set W and
    globally smooth maps psi, phi such that psi o phi is the identity and
    W intersect M is W intersect the image of phi. This module proves the
    local inverse identity, the global homeomorphism onto the image, the
    inverse differential relations, the tangent-range formula, and the
    implication from Allard charts to Federer's smooth-submanifold
    predicate. Projection smoothness and the converse chart construction
    are outside its scope. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals topology.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness FiniteCoordinates NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialInverseIdentities NormClassZeroTopology NormOpenPreimage NormMetric
  NormBoundedLinearTopology NormFiniteLinearBound LinearRankUP LinearInjectiveRank TangentConeUP TangentConeLocal
  NormLinearLeftInverseBound TangentEmbeddingUP TangentEmbeddingImage TangentOpenDomain
  NormOpenDomainLaws NormLinearDomainLaws FiniteNormLinearRangeClosed EuclideanSubmanifoldUP
  FiniteInnerSmoothSubmanifoldUP SmoothSubmanifoldParametrisationsUP
  SmoothParametrisationStraightening MetricSubsetBackground MetricSubsetCorestriction HomeomorphismUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Charts.
Variable R : realType.
Variables n m : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation RM d := (real_norm_metric_space (hN d)).

(** Source for [is_allard_chart]: Allard 2.5, p. 422; blueprint al:2.5.
    The maps and their left-inverse identity are global. Openness of W and
    membership of the base point are kept explicit. *)
Record is_allard_chart (M : set (E n)) (a : E n) (W : set (E n))
    (psi : E n -> E m) (phi : E m -> E n) : Prop := {
  allard_chart_open : @open (RM n) W;
  allard_chart_mem : W a;
  allard_chart_psi_smooth : norm_class_all_orders (hN n) (hN m) setT psi;
  allard_chart_phi_smooth : norm_class_all_orders (hN m) (hN n) setT phi;
  allard_chart_cancel : cancel phi psi;
  allard_chart_image : M `&` W = range phi `&` W
}.

(** Source for [is_allard_smooth_submanifold]: the global-chart predicate
    of Allard 2.5, p. 422, universally quantified over the points of M. *)
Definition is_allard_smooth_submanifold (M : set (E n)) :=
  forall a, M a -> exists W psi phi, is_allard_chart M a W psi phi.

(** Source for [allard_chart_interior]: an open chart neighbourhood is an
    interior domain at each of its points. *)
Lemma allard_chart_interior M a W psi phi x :
  is_allard_chart M a W psi phi -> W x -> norm_domain_interior (N n) W x.
Proof.
move=> hC hx; have hO := allard_chart_open hC.
exact: (proj2 (@norm_domain_interior_neighbourhood R (E n) (N n) (hN n) W x)
  (open_nbhs_nbhs (conj hO hx))).
Qed.

(** Source for [allard_chart_base_inverse]: the first assertion of
    blueprint new:charts, phi o psi is the identity on W intersect M. *)
Theorem allard_chart_base_inverse M a W psi phi x :
  is_allard_chart M a W psi phi -> M x -> W x -> phi (psi x) = x.
Proof.
move=> hC hMx hWx; have hx : (M `&` W) x := conj hMx hWx.
rewrite (allard_chart_image hC) in hx; move: hx=> [[u _ hxu] _].
by rewrite -hxu (allard_chart_cancel hC).
Qed.

(** Source for [allard_chart_range_self]: every value of phi belongs to
    its image. *)
Lemma allard_chart_range_self (phi : E m -> E n) u : range phi (phi u).
Proof. by exists u. Qed.

(** Source for [allard_chart_forward]: phi, regarded as a map from the
    whole parameter space to its image with the subspace topology. *)
Definition allard_chart_forward (phi : E m -> E n) (u : RM m) :
    metric_subset (fun y : RM n => range phi y) :=
  @metric_subset_corestriction R (RM n) (RM m) (range phi) phi
    (@allard_chart_range_self phi) u.

(** Source for [allard_chart_backward]: psi on the image of phi. *)
Definition allard_chart_backward (phi : E m -> E n) (psi : E n -> E m)
    (y : metric_subset (fun z : RM n => range phi z)) : RM m :=
  psi (val y).

Section Homeomorphism.
Variables (M : set (E n)) (a : E n) (W : set (E n)).
Variables (psi : E n -> E m) (phi : E m -> E n).
Hypothesis hC : is_allard_chart M a W psi phi.

(** Source for [allard_chart_homeomorphism]: blueprint new:charts, phi is
    a homeomorphism of the whole parameter space onto its image, with
    inverse supplied by psi. *)
Theorem allard_chart_homeomorphism :
  is_homeomorphism_with_inverse (allard_chart_forward phi)
    (allard_chart_backward (phi := phi) psi).
Proof.
constructor.
- apply: metric_subset_corestriction_continuous=> u.
  exact: (@norm_class_zero_continuous_at R (E m) (E n) (N m) (N n) (hN m) (hN n)
    setT phi u (norm_class_continuous (allard_chart_phi_smooth hC 0%N)) I).
- move=> y O hO.
  have hc := @norm_class_zero_continuous_at R (E n) (E m) (N n) (N m) (hN n) (hN m)
    setT psi (val y) (norm_class_continuous (allard_chart_psi_smooth hC 0%N)) I O hO.
  exact: (@metric_subset_inclusion_continuous R (RM n) (range phi) y _ hc).
- move=> u; change (psi (phi u) = u); exact: (allard_chart_cancel hC u).
- move=> y; apply: val_inj; change (phi (psi (val y)) = val y).
  have [u _ hu] := set_valP y; by rewrite -hu (allard_chart_cancel hC).
Qed.

End Homeomorphism.

Section Differentials.
Variables (M : set (E n)) (a : E n) (W : set (E n)).
Variables (psi : E n -> E m) (phi : E m -> E n).
Variables (Dpsi : E n -> Hom (E n) (E m)) (Dphi : E m -> Hom (E m) (E n)).
Hypothesis hC : is_allard_chart M a W psi phi.
Hypothesis hDpsi : is_norm_class_one_field (N n) (N m) setT psi Dpsi.
Hypothesis hDphi : is_norm_class_one_field (N m) (N n) setT phi Dphi.

(** Source for [allard_chart_differential_inverse]: differentiating the
    global identity psi o phi = id gives Dpsi(phi(u)) o Dphi(u) = id. *)
Theorem allard_chart_differential_inverse u :
  hom_comp (Dpsi (phi u)) (Dphi u) = hom_of_linear (linear_id (E m)).
Proof.
exact: (@norm_differentials_left_inverse R (E m) (E n) (N m) (N n) (hN m) (hN n)
  setT setT phi psi u (Dphi u) (Dpsi (phi u)) (fun _ _ => I)
  (fun u _ => allard_chart_cancel hC u) (norm_class_one_differential hDphi I)
  (norm_class_one_differential hDpsi I)).
Qed.

(** Source for [allard_chart_tangent_range]: blueprint new:charts, at a
    point x of W intersect M the tangent cone is the range of Dphi(psi x).
    The proof uses the embedding form of Federer 3.1.21 and local
    invariance of tangent cones. *)
Theorem allard_chart_tangent_range x :
  M x -> W x -> norm_tangent_cone (N n) M x = range (Dphi (psi x)).
Proof.
move=> hMx hWx; have hxInv := allard_chart_base_inverse hC hMx hWx.
have hpBound : norm_bounded_linear (N n) (N m) (Dpsi (phi (psi x))).
  exact: (@norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (hN n) (hN m) n
    (@coordinate_basis R n) (@coordinate_basisP R n) (Dpsi (phi (psi x)))).
have hLeft : cancel (Dphi (psi x)) (Dpsi (phi (psi x))).
  move=> w; have hw := congr1 (fun L : Hom (E m) (E m) => L w)
    (allard_chart_differential_inverse (psi x)).
  by rewrite hom_compE hom_of_linearE /= in hw.
have hLower := @norm_linear_left_inverse_lower_bound R (E m) (E n) (N m) (N n)
  (hN n) (Dphi (psi x)) (Dpsi (phi (psi x))) hpBound hLeft.
have hInv : norm_inverse_continuous_on_set (N m) (N n) setT phi (psi x).
  move=> e he.
  have [d [hd hc]] := @norm_class_zero_local_control R (E n) (E m) (N n) (N m)
    (hN n) setT psi (phi (psi x)) e
    (norm_class_continuous (allard_chart_psi_smooth hC 0%N)) I he.
  exists d; split=>// y _ hy.
  have [_ hye] := hc (phi y) hy.
  by rewrite (allard_chart_cancel hC y) (allard_chart_cancel hC (psi x)) in hye.
have hEmb := @norm_tangent_embedding_image R (E m) (E n) (N m) (N n)
  (hN m) (hN n) setT setT phi (psi x) (Dphi (psi x))
  (norm_class_one_differential hDphi I) hLower
  (@finite_norm_linear_range_closed R (E m) (E n) (N n) (hN n) n
    (@coordinate_basis R n) (@coordinate_basisP R n) (Dphi (psi x))) hInv.
rewrite (@norm_tangent_open_domain R (E m) (N m) (hN m) setT (psi x)
  (norm_full_domain_interior (N m) (psi x))) in hEmb.
change (range (Dphi (psi x)) = norm_tangent_cone (N n) (range phi) (phi (psi x))) in hEmb.
rewrite hxInv in hEmb.
have hTanM := @norm_tangent_open_restriction R (E n) (N n) M W x
  (allard_chart_interior hC hWx).
have hTanI := @norm_tangent_open_restriction R (E n) (N n) (range phi) W x
  (allard_chart_interior hC hWx).
rewrite -hTanM (allard_chart_image hC) hTanI; exact: (esym hEmb).
Qed.

(** Source for [allard_chart_tangent_inverse]: the derivative of psi
    restricted to Tan(M,x) is the inverse of the derivative of phi. *)
Theorem allard_chart_tangent_inverse x v :
  M x -> W x -> norm_tangent_cone (N n) M x v ->
  Dphi (psi x) (Dpsi x v) = v.
Proof.
move=> hMx hWx hv; rewrite (allard_chart_tangent_range hMx hWx) in hv.
move: hv=> [w _ hwv]; rewrite -hwv.
have hc := congr1 (fun L : Hom (E m) (E m) => L w)
  (allard_chart_differential_inverse (psi x)).
rewrite hom_compE hom_of_linearE /= in hc.
have hxInv := allard_chart_base_inverse hC hMx hWx.
rewrite hxInv in hc.
by rewrite hc.
Qed.

End Differentials.
End Charts.

(** Source for [allard_implies_federer_smooth]: the forward part of the
    final assertion of blueprint new:charts. Restricting the global
    parametrisation to the inverse image of the chart neighbourhood gives
    an open constant-rank parametrisation. Federer's smooth chart theorem
    then gives one straightening chart of every finite class, including
    dimension zero. *)
Theorem allard_implies_federer_smooth (R : realType) n m (M : set (R_n R n)) :
  @is_allard_smooth_submanifold R n m M -> @is_euclidean_smooth_submanifold R n m M.
Proof.
move=> hM; apply: smooth_open_parametrisations_submanifold=> a ha.
have [W [psi [phi hC]]] := hM a ha.
pose Q := [set u | setT u /\ W (phi u)].
have hWopen := allard_chart_open hC.
have hWa := allard_chart_mem hC.
have hCancel := allard_chart_cancel hC.
have hPsi0 := norm_class_continuous (allard_chart_psi_smooth hC 0%N).
have hPhi0 := norm_class_continuous (allard_chart_phi_smooth hC 0%N).
have hQopen : @open (real_norm_metric_space (inner_norm_real_norm
    (@euclidean_inner_productP R m))) Q.
  exact: (norm_class_zero_open_preimage hPhi0 hWopen).
have hQint u (hu : Q u) : norm_domain_interior
    (inner_norm (@euclidean_inner_productP R m)) Q u.
  exact: (proj2 (@norm_domain_interior_neighbourhood R (R_n R m)
    (inner_norm (@euclidean_inner_productP R m))
    (inner_norm_real_norm (@euclidean_inner_productP R m)) Q u)
    (open_nbhs_nbhs (conj hQopen hu))).
have hPhi : norm_class_all_orders
    (inner_norm_real_norm (@euclidean_inner_productP R m))
    (inner_norm_real_norm (@euclidean_inner_productP R n)) Q phi.
  move=> k; apply: (@norm_class_open_restriction R (R_n R m) (R_n R n)
    (inner_norm (@euclidean_inner_productP R m)) (inner_norm (@euclidean_inner_productP R n))
    (inner_norm_real_norm (@euclidean_inner_productP R m))
    (inner_norm_real_norm (@euclidean_inner_productP R n)) setT Q phi k
    (fun u _ => I) hQint).
  exact: (allard_chart_phi_smooth hC k).
have hDphi : norm_class_one (inner_norm (@euclidean_inner_productP R m))
    (inner_norm (@euclidean_inner_productP R n)) Q phi.
  exact: (norm_class_firstP (inner_norm_real_norm (@euclidean_inner_productP R m))
    (inner_norm_real_norm (@euclidean_inner_productP R n)) Q phi).1 (hPhi 1%N).
have [D hD] := hDphi.
have hDpsi : norm_class_one (inner_norm (@euclidean_inner_productP R n))
    (inner_norm (@euclidean_inner_productP R m)) setT psi.
  exact: (norm_class_firstP (inner_norm_real_norm (@euclidean_inner_productP R n))
    (inner_norm_real_norm (@euclidean_inner_productP R m)) setT psi).1
    (allard_chart_psi_smooth hC 1%N).
have [Dp hDp] := hDpsi.
have hRank u (hu : Q u) : has_linear_rank (D u) m.
  have hComp := @norm_differentials_left_inverse R (R_n R m) (R_n R n)
    (inner_norm (@euclidean_inner_productP R m)) (inner_norm (@euclidean_inner_productP R n))
    (inner_norm_real_norm (@euclidean_inner_productP R m))
    (inner_norm_real_norm (@euclidean_inner_productP R n)) Q setT phi psi u (D u)
    (Dp (phi u)) (fun _ _ => I) (fun u _ => hCancel u) (norm_class_one_differential hD hu)
    (norm_class_one_differential hDp I).
  apply: (@linear_injective_rank R (R_n R m) (R_n R n) m
    (@coordinate_basis R m) (@coordinate_basisP R m) n
    (@coordinate_basis R n) (@coordinate_basisP R n) (D u)).
  move=> x y hxy.
  have hx := congr1 (fun L : Hom (R_n R m) (R_n R m) => L x) hComp.
  have hy := congr1 (fun L : Hom (R_n R m) (R_n R m) => L y) hComp.
  rewrite hom_compE hxy hom_of_linearE /= in hx.
  rewrite hom_compE hom_of_linearE /= in hy.
  exact: (eq_trans (esym hx) hy).
have haInv : phi (psi a) = a := allard_chart_base_inverse hC ha hWa.
have hQa : Q (psi a).
  split; first exact: I.
  by rewrite haInv.
have hBase : (phi @` Q) a.
  exists (psi a); [exact: hQa | exact: haInv].
have hInto u (hu : Q u) : M (phi u).
  have hx : (range phi `&` W) (phi u).
    split; last exact: hu.2; exact: (allard_chart_range_self phi u).
  rewrite -(allard_chart_image hC) in hx; exact: hx.1.
exists m,Q,phi,D; split; first exact: leqnn.
split; first exact: hPhi.
split; first exact: hD.
split; first exact: hInto.
split; first exact: hBase.
split; first exact: hRank.
move=> V hVQ hV.
pose P := [set x : R_n R n | setT x /\ V (psi x)].
have hPopen : @open (real_norm_metric_space (inner_norm_real_norm
    (@euclidean_inner_productP R n))) P.
  exact: (norm_class_zero_open_preimage hPsi0 hV).
pose O := [set x : R_n R n | W x /\ P x].
have hOopen : @open (real_norm_metric_space (inner_norm_real_norm
    (@euclidean_inner_productP R n))) O.
  change (@open (real_norm_metric_space (inner_norm_real_norm
    (@euclidean_inner_productP R n))) (W `&` P)).
  apply: openI; [exact: hWopen | exact: hPopen].
exists O; split=>//.
apply/seteqP; split=> x.
- move=> [u hu <-]; have huQ := hVQ u hu.
  split; first exact: (hInto u huQ).
  split; first exact: huQ.2.
  split=>//; by rewrite hCancel.
- move=> [hMx [hWx [_ hVx]]].
  have hxInv := allard_chart_base_inverse hC hMx hWx.
  exists (psi x); last exact: hxInv.
  exact: hVx.
Qed.
