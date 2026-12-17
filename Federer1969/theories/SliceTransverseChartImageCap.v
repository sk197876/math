(** Federer (1969), 4.3.11, pp. 448–449: the upper density
    bounds imply a bounded signed coordinate density.
    In a compact chart, combine 2.10.19(1), p. 181, with
    the Lipschitz Hausdorff inequality of 2.10.11, p. 176,
    and the image variation of 4.1.14, p. 371. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormOpenDomainLaws HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric CurrentSpaces CurrentMassSealed FlatCurrentsUP CurrentDomain
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentFlatLipschitzPushforwardSealed MeasureUP MeasureBasic MeasureNullModification
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue HausdorffMeasure
  HausdorffRestrictedLipschitz LipschitzUP SliceTransverseAmbientImageBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ImageCap.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation U a := (fun _ : E a=>True).
Local Notation hU a := (fun (x:E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation C a := (@current_space R h2 a (U a) (hU a) m).
Local Notation Rep a := (@is_integration_representable_current R h2 a m (U a) (hU a)).
Local Notation Mass a := (@CurrentMass.value R h2 a m (U a) (hU a)).
Local Notation spt a := (@current_support R h2 a (U a) (hU a) m).
Local Notation G a T hT := (@CurrentOpenAmbientVariation.value R h2 a m (U a) (hU a) T hT).
Local Notation H a := (@hausdorff_measure R (IT a) m).
Variables (Phi : E N->E m) (Psi : E m->E N) (D : E N->Hom (E N) (E m)).
Hypotheses (hPhi : is_norm_class_one_field (NX N) (NX m) (U N) Phi D)
  (hLocal : @is_locally_metric_lipschitz R (XT N) (XT m) (U N) Phi).
Variables L M c : R.
Hypotheses (hL : 0<L) (hPhiB : forall x y, NX m (Phi x-Phi y)<=L*NX N (x-y))
  (hPsiB : @is_metric_lipschitz_bound R (IT m) (IT N) (U m) Psi M) (hc : 0<=c).
Variables (T : C N) (hT : @is_flat_current R h2 N m (U N) (hU N) T)
  (hRep : Rep N T).
Hypotheses (hTM : (Mass N T< +oo)%E)
  (hInv : forall x,spt N T x -> Psi (Phi x)=x)
  (hCap : forall A, A `<=` spt N T -> (G N T hRep A<=c%:E*H N A)%E).
Local Notation P := (@CurrentFlatLipschitzPushforward.value R h2 N m m
  (U N) (U m) (hU N) (hU m) Phi (fun _ _=>Logic.I) hLocal T hT).
Local Notation cap := (L^+m*c*M^+m).

(** Source for [slice_transverse_chart_image_cap]: an actual
    bound by Lebesgue measure for the coordinate current of
    Federer 4.3.11, p. 449. *)
Theorem slice_transverse_chart_image_cap :
  exists hP : Rep m P, 0<=cap /\
    forall A : set (XT m),(G m P hP A<=cap%:E*@euclidean_lebesgue_measure R m A)%E.
Proof.
have [hP hPBound] := @slice_transverse_ambient_image_bound R h2 N m m Phi D hPhi hLocal L hL hPhiB
  T hT hTM.
have hL0 := exprn_ge0 m (ltW hL).
have hM0 := exprn_ge0 m hPsiB.1.
exists hP; split; first exact: (mulr_ge0 (mulr_ge0 hL0 hc) hM0).
move=> A.
pose B := (Phi @^-1` A) `&` spt N T.
have hSub : B `<=` Psi @` A.
  move=> x [hx hxT]; exists (Phi x); [exact: hx|exact: (@hInv x hxT)].
have hMu := @current_open_ambient_variation_measure R h2 N m (U N) (hU N) T hRep.
have hCarried := @current_open_ambient_variation_carried R h2 N m (U N) (hU N) T hRep.
have eB : G N T hRep (Phi @^-1` A)=G N T hRep B.
  apply: (@measure_null_modification_value R (XT N) (G N T hRep) hMu _ _ (~` spt N T) hCarried).
  move=> x hx; have hxT : spt N T x by apply: contrapT=> h; exact: hx h.
  by split=> [hxA|[hxA _]]; first split.
have hBound := hPBound hRep A.
rewrite eB in hBound.
have hH := @hausdorff_measure_is_measure R (IT N) m.
have hHBound := @hausdorff_lipschitz_on_bound R (IT m) (IT N) (U m) Psi M m A hPsiB (subsetT A).
rewrite (euclidean_hausdorff_spherical_lebesgue A).1 in hHBound.
have hStep := le_trans (@measure_mono R (IT N) (H N) hH _ _ hSub) hHBound.
have hC0 : (0<=c%:E)%E by rewrite lee_fin.
have hL0E : (0<=(L^+m)%:E)%E by rewrite lee_fin.
have hBS : B `<=` spt N T by move=> x hx; exact: hx.2.
have hMain := le_trans (@hCap B hBS) (lee_wpmul2l hC0 hStep).
apply: le_trans hBound _.
apply: le_trans (lee_wpmul2l hL0E hMain) _.
by rewrite !muleA -!EFinM.
Qed.
End ImageCap.
