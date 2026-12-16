(** MK2, Remark 4.9. A test field compactly supported in the
    open cylinder extends by zero to the ambient domain.
    Its first variation vanishes by ambient stationarity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormMetricContinuity NormClassOneUP
  NormRegularity NormRegularityLocal NormRegularityOperations NormDifferentialUP
  NormDifferentialLocal NormDifferentialDirectional NormDifferentialLinear NormClassOneActualField SmoothCompactSet
  NormOpenDomainLaws NormBoundedLinearTopology InnerNormTopologyAdapters.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardFirstVariationFunctional.
From MK2 Require Import HeightClassOneStationarity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightStationaryRestriction.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation E := (inner_metric_space hP).
Local Notation Y := (real_norm_metric_space NX).
Local Notation GB := (grassmann_bundle R n m).
Local Notation Ext := (@mk2_height_extend_differential R n).
Local Notation Test := (@is_first_variation_test_field R n).
Local Notation Spt := (@first_variation_support R n).

Lemma mk2_height_extend_test_field (G : set E) (g : X -> X) (D : X -> H) :
  Test G g D ->
  let f x := if `[<G x>] then g x else 0 in
  Test setT f (Ext G D) /\ Spt setT f `<=` G.
Proof.
move=> [hG hg hD hC] f.
pose K := Spt G g.
have hK : compact (K : set Y) := hC.
have hKC := compact_closed (@metric_hausdorff R Y) hK.
have hKN x (hx : ~K x) : f x = 0.
  rewrite /f; case: asboolP=> hGX //.
  case: (pselect (g x = 0))=> // hNZ; exfalso; apply: hx; split=> //.
  exact: subset_closure hNZ.
have hS : closure [set x : Y | f x <> 0] `<=` K.
  rewrite [X in _ `<=` X]((closure_id (K : set Y)).1 hKC).
  apply: closureS=> x hX; apply: contrapT=> hOut; apply: hX; exact: hKN.
have hF : norm_class_all_orders NX NX setT f.
  move=> k; apply: norm_class_local_representatives=> x _.
  case: (pselect (G x))=> hx.
  - exists G,g; split=> //; split; first by [].
    split; first exact: hg k.
    by move=> y hy; rewrite /f (asboolT hy).
  - pose O : set Y := ~` K.
    have hOpen : open O := closed_openC hKC.
    have hI y (hy : O y) : norm_domain_interior N O y.
      exact: (norm_domain_interior_neighbourhood NX O y).2 (open_nbhs_nbhs (conj hOpen hy)).
    exists O,(fun _ : X=>0); split.
    + by move=> hy; exact: hx hy.1.
    + split; first by [].
      split; first exact: norm_class_constant hI.
      by move=> y hy; rewrite hKN.
have hDiff x : has_norm_differential N N setT f x (Ext G D x).
  have [F hF1] := (norm_class_firstP NX NX setT f).1 (hF 1%N).
  have hFull := norm_class_one_differential hF1 (I : setT x).
  suff he : F x=Ext G D x by rewrite -he.
  rewrite /Ext /mk2_height_extend_differential; case: asboolP=> hx.
  - have hGI : norm_domain_interior N G x.
      exact: (norm_domain_interior_neighbourhood NX G x).2 (open_nbhs_nbhs (conj hG hx)).
    have hLoc := norm_differential_restrict (fun _ _=>I) hGI hFull.
    have hLoc' : has_norm_differential N N G g x (F x).
      apply: (norm_differential_domain_agreement NX _ hLoc).
      by move=> y hy; rewrite /f (asboolT hy).
    exact (@norm_differential_unique R X X N N NX NX G g x (F x) (D x)
      hLoc' (norm_class_one_differential hD hx)).
  - pose O : set Y := ~` K.
    have hXO : O x by move=> h; exact: hx h.1.
    have hI := (norm_domain_interior_neighbourhood NX O x).2
      (open_nbhs_nbhs (conj (closed_openC hKC) hXO)).
    have hLoc := norm_differential_restrict (fun _ _=>I) hI hFull.
    have hLoc' : has_norm_differential N N O (fun _=>0) x (F x).
      apply: (norm_differential_domain_agreement NX _ hLoc).
      by move=> y hy; rewrite hKN.
    exact (@norm_differential_unique R X X N N NX NX O (fun _=>0) x (F x) 0
      hLoc' (@norm_differential_constant R X X N N NX NX O x 0 hI)).
have he : Spt setT f = closure [set x : Y | f x<>0].
  by apply/seteqP; split=> x; [case|split].
rewrite he; split.
- split; first exact: openT.
  + exact: hF.
  + apply: (@norm_class_one_actual_field R X X N N NX NX setT f (Ext G D)); first exact: (norm_class_firstP NX NX setT f).1 (hF 1%N).
    by move=> x _; exact: hDiff x.
  + rewrite he.
    exact (@subclosed_compact Y _ _ (@closed_closure Y _) hK hS).
- by move=> x hx; exact: (hS x hx).1.
Qed.

Lemma mk2_height_stationarity_restrict (V : set GB -> \bar R) (W G : set E) :
  is_varifold V -> open W -> G `<=` W -> is_stationary_in V W ->
  forall g D, Test G g D -> @has_simplified_first_variation_value R n m V (Ext G D) 0%E.
Proof.
move=> hV hW hGW hStat g D hg.
pose f x := if `[<G x>] then g x else 0.
have [hF hS] := mk2_height_extend_test_field hg.
have [M [hM hB]] := test_field_bounded hF.
have hSW : closure [set y : Y | f y <> 0] `<=` W.
  move=> x hx; exact: hGW x (hS x (conj I hx)).
have hVal := @first_variation_bound R n m V W f (Ext G D) M hV hF hSW hM hB.
rewrite -(total_first_variation_open V hW) hStat mule0 lee_fin normr_le0 in hVal.
move/eqP: hVal=> h0.
have hInt := first_variation_integral hV hF.
by rewrite h0 in hInt.
Qed.
End HeightStationaryRestriction.
