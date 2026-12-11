(** Federer (1969), 4.1.31(2), pp. 389–390, and 4.2.26, p. 432.
    Constancy in top degree yields ordinary boundary support
    avoidance for a balanced current on an affine plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentBoundary CurrentBoundarySupport
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions LipschitzUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatSupportSectionRecovery
  FlatChainsModNuCongruence NuRepresentativeDefinition
  NuSubmanifoldModularSupportImage NuSubmanifoldPlaneRepresentative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldPlaneBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Local Notation m := j.+1.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d :=
  (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation Full d := (@setT (X d)).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (NX d) x).
Local Notation C d := (@current_space R h2 d (Full d) (hFull d) m).
Local Notation Flat d p := (@is_flat_current R h2 d p (Full d) (hFull d)).
Local Notation Bal d := (@nu_representative R h2 d (Full d) (hFull d) nu m).
Local Notation bd d := (@current_boundary R h2 d j (Full d) (hFull d)).
Local Notation spt d p := (@current_support R h2 d (Full d) (hFull d) p).
Local Notation sptNu d := (@nu_support R h2 d (Full d) (hFull d) nu j).
Local Notation img a b f :=
  (fun (x : X a) (_ : True) => (Logic.I : Full b (f x))).
Local Notation Push p a b f hf :=
  (@CurrentFlatLipschitzPushforward.value R h2 a b p
    (Full a) (Full b) (hFull a) (hFull b) f (img a b (f%function)) hf).
Hypothesis hTop : forall (P : C m) (x : X m),
  Bal m P -> ~ sptNu m (bd m P) x -> ~ spt m j (bd m P) x.
Variables (f : X m -> X n) (g : X n -> X m).
Hypothesis hf : @is_locally_metric_lipschitz R (XT m) (XT n) (Full m) f.
Hypothesis hg : @is_locally_metric_lipschitz R (XT n) (XT m) (Full n) g.
Hypothesis hgf : cancel f g.
Hypothesis hIso : forall x y, NX n (f x - f y) = NX m (x - y).
Hypothesis hLip : @is_metric_lipschitz_bound R (XT n) (XT m) (Full n) g 1.
Local Notation A := (f @` Full m).

(** Source for [nu_submanifold_plane_boundary_avoidance]: flatten to
    top degree as in 4.1.31(2), then apply the modular top constancy
    from the extension on p. 432. Push both the boundary and its
    modular support through the section and projection. *)
Lemma nu_submanifold_plane_boundary_avoidance (T : C n) (hTF : Flat n m T)
    (a : X n) :
  Bal n T -> spt n m T `<=` A -> A a ->
  ~ sptNu n (bd n T) a -> ~ spt n j (bd n T) a.
Proof.
move=> hRep hSup hA hNo.
pose P := Push m n m g hg T hTF.
have hPR := @nu_submanifold_plane_representative R h2 n m nu
  (hFull n) (hFull m) f g hg T hTF hRep hSup hgf hIso hLip.
have hSection x (hx : A x) : f (g x) = x.
  by have [y _ <-] := hx; rewrite hgf.
pose hPF : Flat m m P := (@CurrentFlatLipschitzPushforward.laws R h2
  n m m (Full n) (Full m) (hFull n) (hFull m) g (img n m g) hg T hTF).1.
have eP : Push m m n f hf P hPF = T :=
  @current_flat_support_section_recovery R h2 n m m
    (Full n) (Full m) (hFull n) (hFull m) g f (img n m g) (img m n f)
    hg hf T hTF (fun x hx => hSection x (hSup x hx)).
have hBTI := nu_global_boundary_integral_flat
  (rectifiable_current_is_integral_flat hRep.1).
have hBPI := nu_global_boundary_integral_flat
  (rectifiable_current_is_integral_flat hPR.1).
have hBTF := integral_flat_current_is_flat hBTI.
have hBPF := integral_flat_current_is_flat hBPI.
have eBT := @current_flat_lipschitz_pushforward_boundary R h2 n m j
  (Full n) (Full m) (hFull n) (hFull m) g (img n m g) hg T hTF hBTF.
have eBP := @current_flat_lipschitz_pushforward_boundary R h2 m n j
  (Full m) (Full n) (hFull m) (hFull n) f (img m n f) hf P hPF hBPF.
have hSptB x (hx : spt n j (bd n T) x) : A x :=
  hSup x (@current_boundary_support_subset R h2 n j (Full n) (hFull n)
    T x hx).
have hNoP : ~ sptNu m (bd m P) (g a).
  rewrite eBT => hPa.
  have [x hx ex] := @nu_submanifold_modular_support_image R h2 nu j n m
    g hg (bd n T) hBTF hBTI (g a) hPa.
  have hxA := hSptB x (@federer_4_2_26_support_subset R h2 n (Full n)
    (hFull n) nu j (bd n T) hBTI x hx).
  have e : x = a by rewrite -(hSection x hxA) ex (hSection a hA).
  by apply: hNo; rewrite -e.
have hOrd := @hTop P (g a) hPR hNoP.
rewrite -eP eBP => hBa.
have [y hy ey] := @current_flat_lipschitz_pushforward_support R h2 m n j
  (Full m) (Full n) (hFull m) (hFull n) f (img m n f) hf
  (bd m P) hBPF a hBa.
apply: hOrd.
by rewrite -ey hgf.
Qed.
End NuSubmanifoldPlaneBoundary.
