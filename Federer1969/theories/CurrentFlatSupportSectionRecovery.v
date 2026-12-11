(** Federer (1969), 4.1.15, p.373,
    as used in 4.1.31(2), p.390:
    a left inverse on the actual
    support recovers an original flat current.
    The maps need not be inverse
    away from that support. Use the
    preceding composition and support-coincidence laws. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic MetricLocalLipschitzComposition
  CurrentSpaces CurrentSupportGeometry FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzComposition
  CurrentFlatLipschitzSupportAgreement CurrentFlatIdentityPushforward.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section SupportSectionRecovery.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R nu).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variables (U : set X) (V : set Y).
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Hypothesis hV : forall y,V y->norm_domain_interior NY V y.
Variables (f : X->Y) (g : Y->X).
Hypothesis hFImage : forall x,U x->V (f x).
Hypothesis hGImage : forall y,V y->U (g y).
Hypothesis hFLocal : @is_locally_metric_lipschitz R XT YT U f.
Hypothesis hGLocal : @is_locally_metric_lipschitz R YT XT V g.
Variable T : @current_space R h2 n U hU m.
Hypothesis hFlat : @is_flat_current R h2 n m U hU T.
Local Notation PushF := (@CurrentFlatLipschitzPushforward.value R h2 n nu m
  U V hU hV f hFImage hFLocal).
Local Notation PushG := (@CurrentFlatLipschitzPushforward.value R h2 nu n m
  V U hV hU g hGImage hGLocal).

(** Source for [current_flat_support_section_recovery]:
    the support-only recovery argument cited
    in 4.1.31(2). In particular, no
    equality of the maps on a
    whole auxiliary neighbourhood is a premise.
    See Federer 4.1.15, p. 373. *)
Theorem current_flat_support_section_recovery :
  (forall x,@current_support R h2 n U hU m T x->g (f x)=x) ->
  PushG (PushF T hFlat)
    (proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n nu m U V hU hV
      f hFImage hFLocal T hFlat))=T.
Proof.
move=> hSupportInverse.
pose gf := fun x=>g (f x).
pose hGFImage := fun x (hx : U x)=>@hGImage (f x) (@hFImage x hx).
pose hGFLocal := @metric_local_lipschitz_composition R XT YT XT
  U V f g hFImage hFLocal hGLocal.
pose hIdImage := fun x (hx : U x)=>hx.
have hIdBound : @is_metric_lipschitz_bound R XT XT U (fun x=>x) 1.
  split; first exact: ler01.
  by move=> x y _ _; rewrite mul1r.
pose hIdLocal := @metric_lipschitz_is_local R XT XT U (fun x=>x)
  (@metric_lipschitz_of_bound R XT XT U (fun x=>x) 1 hIdBound).
have hSame := @current_flat_lipschitz_support_agreement R h2 n n m U U hU hU
  gf (fun x=>x) hGFImage hIdImage hGFLocal hIdLocal T hFlat hSupportInverse.
have hIdentity := @current_flat_lipschitz_identity_pushforward R h2 n m U hU
  hIdImage hIdLocal T hFlat.
have hComposition := @current_flat_lipschitz_pushforward_composition R h2 n nu n m
  U V U hU hV hU f g hFImage hGImage hFLocal hGLocal T hFlat.
exact: (eq_trans (esym hComposition) (eq_trans hSame hIdentity)).
Qed.
End SupportSectionRecovery.
