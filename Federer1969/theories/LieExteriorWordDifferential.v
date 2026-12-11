(** Federer (1969), 4.1.34, p. 394: differentiate
    the ordered exterior product of the original vector
    fields using 3.1.1(4), p. 210. The product
    and its finite normed domain are the existing sealed
    spaces.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import Hom RealNormUP TensorFamilyUP FamilyUpdate
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  ExteriorGrading FiniteExteriorPowers InnerExteriorPositivity ExteriorNorm
  ExteriorHadamardBound ExteriorWordMultilinear NormedFamilyUP
  NormedFamilySealed NormedFamilyLaws NormDifferentialUP NormDifferentialLocal
  NormDifferentialChain NormDifferentialMultilinear
  NormBoundedMultilinearContinuity LieNormedFamilyDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section LieExteriorWordDifferential.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n p:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Y:=(exterior_power X p).
Local Notation NY:=(@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) p).
Local Notation hNY:=(inner_norm_real_norm
  (@exterior_inner_productP R h2 X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) p)).
Variables (U:X->Prop) (xi:'I_p->X->X) (x:X).
Variable A:'I_p->Hom X X.

(** Source for [lie_exterior_word_differential]: the sum
    of the p single-factor replacements in the vector-field
    calculation of Federer 4.1.34, p. 394. Its
    actual differential exists also for the empty word. *)
Theorem lie_exterior_word_differential:
  norm_domain_interior NX U x ->
  (forall i,has_norm_differential NX NX U (xi i) x (A i)) ->
  exists D:Hom X Y,
    has_norm_differential NX NY U
      (fun y=>e_lambda [ffun i=>xi i y] (ord_tuple p)) x D /\
    forall v,D v=\sum_(i:'I_p)
      e_lambda (family_with (i:=i) [ffun j=>xi j x] (A i v)) (ord_tuple p).
Proof.
move=>hInterior hA.
pose P:=@NormedFamily.space R p (fun _:'I_p=>X).
pose coordinate:=@NormedFamily.coordinate R p (fun _:'I_p=>X).
pose PN:=@NormedFamily.norm R p (fun _:'I_p=>X) (fun _=>NX).
pose hP:=@NormedFamily.laws R p (fun _:'I_p=>X) (fun _=>NX).
pose hPN:=@normed_family_is_norm R p (fun _:'I_p=>X)
  (fun _=>NX) (fun _=>hNX) P coordinate PN hP.
have [F [D [hF [hD hDF]]]]:=@lie_normed_family_differential R p X
  (fun _:'I_p=>X) P NX (fun _=>NX) PN hNX (fun _=>hNX)
  coordinate hP U xi x A hInterior hA.
pose f (a:{ffun 'I_p->X}):=e_lambda a (ord_tuple p).
have hMultilinear:multilinear f:=@exterior_ordered_word_multilinear R X p.
have hBound:forall a:{ffun 'I_p->X},NY (f a)<=1*\prod_i NX (a i).
  move=>a;rewrite mul1r;exact:@exterior_product_norm_bound R h2 X
    (@euclidean_inner_product R n) (@euclidean_inner_productP R n) p a.
have hContinuous:=@norm_bounded_multilinear_continuous R p X Y P NX NY
  hNX hNY coordinate PN hP f (conj hMultilinear (ex_intro _ 1 (conj ler01 hBound))).
have [M [hM hValues]]:=@norm_differential_multilinear R p
  (fun _:'I_p=>X) Y P (fun _=>NX) NY (fun _=>hNX) hNY
  coordinate PN hP f hMultilinear hContinuous (F x).
pose DWord:=hom_comp M D.
exists DWord;split.
- have hChain:=@norm_differential_chain R X P Y NX PN NY hNX hPN hNY
    U (fun _=>True) F (fun z=>f [ffun i=>coordinate i z]) x D M hDF hM.
  have hRestricted:=@norm_differential_restrict R X Y NX NY
    (fun y=>U y /\True) U (fun y=>f [ffun i=>coordinate i (F y)]) x
    DWord (fun y hy=>conj hy I) hInterior hChain.
  apply:(@norm_differential_domain_agreement R X Y NX NY hNX U
    (fun y=>f [ffun i=>coordinate i (F y)])
    (fun y=>e_lambda [ffun i=>xi i y] (ord_tuple p)) x DWord _ hRestricted).
  move=>y _.
  have hAt:[ffun k=>coordinate k (F y)]=[ffun k=>xi k y].
    by apply/ffunP=>i;rewrite !ffunE hF.
  by rewrite /f hAt.
- move=>v;rewrite /DWord hom_compE hValues.
  have hAt:[ffun k=>coordinate k (F x)]=[ffun k=>xi k x].
    by apply/ffunP=>i;rewrite !ffunE hF.
  rewrite hAt;apply:eq_bigr=>i _;by rewrite hD.
Qed.
End LieExteriorWordDifferential.
