(** Federer (1969), 4.1.15, pp. 371–373, as applied in
    4.3.20, p. 460. Recover a locally flat current from the
    image under the section and its inverse on the support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws NormBoundedLinearTopology SmoothCompactSet
  LipschitzUP LipschitzBasic MetricLipschitzComposition MetricLocalLipschitzComposition OpenLocalLipschitzCompact
  CurrentSpaces CurrentWholeSupportClosed CurrentProperSupport CurrentProperSupportRestriction
  SmoothFormPullbackComposition CurrentLipschitzCompositeProperness
  FlatCurrentsUP CurrentLipschitzPushforwardUP CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic CurrentLipschitzPushforwardSmooth
  CurrentLipschitzPushforwardComposition CurrentLipschitzLocalSupportAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentLocalSupportSectionRecovery.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p d : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation M i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation I i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) d).
Local Notation Spt i := (@current_support R h2 i (Full i) (hFull i) d).
Local Notation Loc i := (@is_locally_flat_current R h2 i d (Full i) (hFull i)).
Local Notation Lip i j := (@is_locally_metric_lipschitz R (M i) (M j) (Full i)).
Local Notation Proper i j T f := (@is_current_proper_on_support R h2 i j d
  (Full i) (hFull i) (Full j) T f (I i)).
Local Notation Push i j f hf T hT hp := (@CurrentLipschitzPushforward.value R h2 i j d
  (Full i) (Full j) (hFull i) (hFull j) f (I i) hf T hT hp).
Local Notation Law i j f hf T hT hp := (@CurrentLipschitzPushforward.laws R h2 i j d
  (Full i) (Full j) (hFull i) (hFull j) f (I i) hf T hT hp).

Local Lemma current_local_support_proper_identity (S : C n) (u : X n -> X n) :
  (forall x, Spt n S x -> u x = x) -> Proper n n S u.
Proof.
move=> hU.
apply: (@current_proper_support_compact_loci R h2 n n (Full n) (hFull n)
  (Full n) u (I n) d S).2=> K.
have -> : [set x | Spt n S x /\ smooth_compact_carrier K (u x)] =
    smooth_compact_carrier K `&` Spt n S.
  apply/seteqP; split.
  - by move=> x [hx hK]; rewrite (hU x hx) in hK; split.
  - by move=> x [hK hx]; split; last rewrite (hU x hx).
exact: compact_closedI (smooth_compact_is_compact K)
  (@current_whole_support_closed R h2 n d (hFull n) S).
Qed.

(** Source for [current_local_support_section_recovery]: the same
    recovery on local flat chains as in Federer 4.3.20, p. 460.
    The two properness proofs follow from properness of the
    composite, which equals the identity on the support,
    by 4.1.14–15, pp. 371–373. *)
Theorem current_local_support_section_recovery
    (f : X n -> X p) (g : X p -> X n) (hf : Lip n p f) (hg : Lip p n g)
    (T : C n) (hT : Loc n T) :
  (forall x, Spt n T x -> g (f x)=x) ->
  exists hPf : Proper n p T f,
    let S := Push n p f hf T hT hPf in
    let hS := (Law n p f hf T hT hPf).1 in
    exists hPg : Proper p n S g, Push p n g hg S hS hPg = T.
Proof.
move=> hEq.
pose gf x := g (f x).
pose gi := @current_smooth_composite_image R n p n (Full n) (Full p) (Full n) f g (I n) (I p).
have hgfi : gi = I n := Prop_irrelevance _ _.
have hpGF : @is_current_proper_on_support R h2 n n d (Full n) (hFull n)
    (Full n) T gf gi by rewrite hgfi; exact: current_local_support_proper_identity hEq.
have hf0 := @norm_open_local_lipschitz_class_zero R (X n) (X p) (N n) (N p) (hN n) (hN p)
  (Full n) f (hFull n) hf.
have hg0 := @norm_open_local_lipschitz_class_zero R (X p) (X n) (N p) (N n) (hN p) (hN n)
  (Full p) g (hFull p) hg.
have hpF := (@current_lipschitz_composite_support_properness R h2 n p n d
  (Full n) (Full p) (Full n) (hFull n) f g (I n) (I p) hf0 hg0 T hpGF).1.
pose S := Push n p f hf T hT hpF.
pose hS := (Law n p f hf T hT hpF).1.
have hpG := @current_lipschitz_composite_current_support_proper R h2 n p n d
  (Full n) (Full p) (Full n) (hFull n) (hFull p) f g (I n) (I p) hf0 hg0 T hpGF
  d S (@current_lipschitz_pushforward_support R h2 n p d (Full n) (Full p)
    (hFull n) (hFull p) f (I n) hf T hT hpF).
exists hpF, hpG.
pose hGF := @metric_local_lipschitz_composition R (M n) (M p) (M n)
  (Full n) (Full p) f g (I n) hf hg.
have hId : Lip n n (fun x => x).
  apply: metric_lipschitz_is_local; apply: (@metric_lipschitz_of_bound R (M n) (M n) (Full n) (fun x => x) 1).
  by split; first exact: ler01; move=> x y _ _; rewrite mul1r.
have hpId : Proper n n T (fun x => x) by exact: current_local_support_proper_identity.
have hpGF' : Proper n n T gf := current_local_support_proper_identity hEq.
have hA := @current_lipschitz_pushforward_composition R h2 n p n d
  (Full n) (Full p) (Full n) (hFull n) (hFull p) (hFull n)
  f g (I n) (I p) hf hg T hT hpGF' hpF hpG.
have e := @current_lipschitz_local_support_agreement R h2 n n d (Full n) (Full n)
  (hFull n) (hFull n) gf (fun x => x) (I n) (I n) hGF hId T hT hpGF' hpId hEq.
change (Push n n gf hGF T hT hpGF' = Push p n g hg S hS hpG) in hA.
pose idImage (x : X n) (hx : Full n x) := hx.
have hpId' : @is_current_proper_on_support R h2 n n d (Full n) (hFull n)
    (Full n) T (fun x => x) idImage.
  by rewrite (Prop_irrelevance idImage (I n)).
have hIdE := @current_lipschitz_pushforward_data_independent R h2 n n d
  (Full n) (Full n) (hFull n) (hFull n) (fun x => x) (I n) hId
  idImage hId T hT hT hpId hpId'.
rewrite -hA e hIdE.
exact: (@current_lipschitz_pushforward_identity R h2 n d (Full n) (hFull n) hId T hT hpId').
Qed.
End CurrentLocalSupportSectionRecovery.
