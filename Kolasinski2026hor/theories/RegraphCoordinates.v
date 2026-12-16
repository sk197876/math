(** MK2, Remark 5.2. The projected map is locally invertible and
    its inverse changes the graph parametrisation to the tangent plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator NormDifferentialUP NormDifferentialLinear
  NormDifferentialLocal NormDifferentialChain NormDifferentialInverseIdentities NormDifferentialSubtraction
  NormClassOneUP NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormClassOneLinearPostcompose NormClassOneActualField NormFiniteLinearBound
  NormDiffeomorphismUP NormOpenDomainLaws.
From MK2 Require Import RegraphLocalInverse.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphCoordinates.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation Base r := ([set x : Y | NY (x-0)<r]).

Theorem mk2_5_2_regraph_coordinates (f : Y -> X) (Df : Y -> Hom Y X)
    (p q : Hom X Y) (j : Hom Y X) (Q : Hom X X) (k : nat) :
  (1<=k)%N ->
  norm_class hNY NX setT f k -> is_norm_class_one_field NY N setT f Df ->
  f 0 = 0 -> cancel f p ->
  Q = hom_comp j q -> (forall z, Q z = z <-> range (Df 0) z) ->
  let F x := q (f x) in
  exists r (G : Y -> Y) (DG : Y -> Hom Y Y), 0<r /\
    let U := Base r in let V := F @` U in
    let g y := f (G y) in
    [ /\ is_norm_diffeomorphism hNY hNY U V F G k,
      is_norm_class_one_field NY NY V G DG,
      norm_class hNY NX V g k,
      f @` U = g @` V &
      (forall y, V y ->
        (cancel (hom_comp q (Df (G y))) (DG y) /\
          cancel (DG y) (hom_comp q (Df (G y)))) /\
        has_norm_differential NY N V g y (hom_comp (Df (G y)) (DG y))) /\
      [ /\ V 0, G 0 = 0, hom_comp (Df (G 0)) (DG 0) = j &
        has_norm_differential NY N V (fun y=>g y-j y) 0 0 ] ].
Proof.
move=> hk hf hDf hf0 hpf hQ hIm F.
have hpB := @norm_finite_linear_bounded R X Y N NY NX hNY n _ (@coordinate_basisP R n) p.
have hqB := @norm_finite_linear_bounded R X Y N NY NX hNY n _ (@coordinate_basisP R n) q.
have hpD := @norm_differential_linear R X Y N NY NX hNY setT (f 0) p
  (norm_full_domain_interior _ _) hpB.
have hPId := @norm_differentials_left_inverse R Y X NY N hNY NX setT setT f p
  0 (Df 0) p (fun _ _=>I) (fun u _=>hpf u) (norm_class_one_differential hDf I) hpD.
have hPJ : cancel (Df 0) p.
  by move=> u; exact: (congr1 (fun L : Hom Y Y=>L u) hPId).
pose DF x := hom_comp q (Df x).
have hDF := @norm_class_one_linear_postcompose R Y X Y NY N NY hNY hNY setT f Df q hDf hqB.
have hFF := @norm_class_postcompose_linear R Y X Y NY N NY hNY NX hNY setT f q k hqB hf.
have hDFI : injective (DF 0).
  move=> a b he.
  have hQa : Q (Df 0 a) = Df 0 a by apply/hIm; exists a.
  have hQb : Q (Df 0 b) = Df 0 b by apply/hIm; exists b.
  have hQF u : Q (Df 0 u) = j (DF 0 u) by rewrite hQ /DF !hom_compE.
  have hAB : Q (Df 0 a) = Q (Df 0 b) by rewrite !hQF he.
  apply: (can_inj hPJ).
  by move: hAB; rewrite hQa hQb.
have [r [G [hr hG]]] := @mk2_regraph_local_inverse R m F DF k hDF hFF hDFI.
pose U := Base r.
pose V := F @` U.
pose g y := f (G y).
have hGk := norm_diffeomorphism_inverse_class hG.
have hG1 := norm_class_lower hk hGk.
have [DG hDG] := (norm_class_firstP hNY hNY V G).1 hG1.
have hg := @norm_class_compose_on R Y Y X NY NY N hNY hNY NX V setT G f k
  (fun _ _=>I) hGk hf.
have hMap := norm_diffeomorphism_left_inverse hG.
have hInv := norm_diffeomorphism_right_inverse hG.
have hR := norm_diffeomorphism_inverse_maps hG.
have hIG : f @` U=g @` V.
  apply/seteqP; split=> z.
  - move=> [x hx <-]; exists (F x); first by exists x.
    by rewrite /g hMap.
  - move=> [y hy <-]; exists (G y); first exact: hR.
    by [].
have hQF0 : F 0 = 0 by rewrite /F hf0 (lin0 (hom_linear q)).
have hU0 : U 0.
  change (NY ((0:Y)-0)<r); by rewrite subrr inner_norm0.
have hV0 : V 0 by exists (0:Y); last exact: hQF0.
have hG0 : G 0 = 0 by rewrite -{1}hQF0 hMap.
have hDGInv y (hy : V y) : cancel (DG y) (DF (G y)).
  have hR0 := norm_class_one_differential hDF (I : setT (G y)).
  have hC := @norm_differentials_left_inverse R Y Y NY NY hNY hNY V setT G F y
    (DG y) (DF (G y)) (fun _ _=>I) hInv (norm_class_one_differential hDG hy) hR0.
  by move=> u; exact: (congr1 (fun L : Hom Y Y=>L u) hC).
have hDFInv y (hy : V y) : cancel (DF (G y)) (DG y).
  have hx := hR y hy.
  have hInt := (norm_class_continuous (norm_diffeomorphism_forward_class hG) hx).1.
  have hFD := norm_differential_restrict (fun z hz=>(I : setT z)) hInt
    (norm_class_one_differential hDF (I : setT (G y))).
  have hGD : has_norm_differential NY NY V G (F (G y)) (DG y).
    rewrite (hInv y hy).
    exact: (norm_class_one_differential hDG hy).
  have hC := @norm_differentials_left_inverse R Y Y NY NY hNY hNY U V F G (G y)
    (DF (G y)) (DG y) (norm_diffeomorphism_maps hG) hMap hFD hGD.
  by move=> u; exact: (congr1 (fun L : Hom Y Y=>L u) hC).
have hDg y (hy : V y) : has_norm_differential NY N V g y (hom_comp (Df (G y)) (DG y)).
  have hGd := norm_class_one_differential hDG hy.
  have hFd := norm_class_one_differential hDf (I : setT (G y)).
  have hC := norm_differential_chain hNY hNY NX hGd hFd.
  exact: (norm_differential_restrict (fun _ hx=>conj hx I) (norm_differential_interior hGd) hC).
exists r,G,DG; split=> //; split=> //; split.
- by move=> y hy; split; [split; [exact: hDFInv|exact: hDGInv]|exact: hDg].
- have h0 : hom_comp (Df (G 0)) (DG 0)=j.
    apply: hom_ext=> u.
    rewrite hom_compE hG0.
    have he : Q (Df 0 (DG 0 u)) = Df 0 (DG 0 u) by apply/hIm; exists (DG 0 u).
    have hi := hDGInv 0 hV0 u.
    rewrite /DF hG0 hom_compE in hi.
    by rewrite -he hQ hom_compE hi.
  split=> //.
  have hD0 := hDg 0 hV0.
  have hjB := @norm_finite_linear_bounded R Y X NY N hNY NX m _ (@coordinate_basisP R m) j.
  have hjD := norm_differential_linear hNY NX (norm_differential_interior hD0) hjB.
  have he := norm_differential_subtract hNY NX hD0 hjD.
  by rewrite h0 subrr in he.
Qed.
End RegraphCoordinates.
