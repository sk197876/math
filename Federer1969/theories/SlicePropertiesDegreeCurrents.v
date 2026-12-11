(** Federer (1969), 4.3.2 (6), pp. 438-439: "If g : R^n -> R^n is
    locally Lipschitzian, then <T,g o f,z> = sum_(y in g^-1{z})
    sign[det Dg(y)] <T,f,y> for L^n almost all z."

    This file proves (6) with Federer's quantifier order: one L^n null
    set outside of which the identity holds as an identity of currents
    (federer_4_3_2_6).  The test-form version federer_4_3_2_6_test_form
    (SlicePropertiesDegreeLocal.v) is kept unchanged.

    The sum.  For L^n almost all z only finitely many terms of the
    family sign[det Dg(y)] <T,f,y>, y in g^-1{z}, are nonzero: <T,f,y> = 0
    unless y in f(spt T) (4.3.1, p. 437), f(spt T) c B(0,M), and
    g^-1{z} cap B(0,M) is finite for L^n almost all z (3.2.20, p. 257).
    The sum is the finite sum over a finite set F c g^-1{z} off which
    all terms vanish; its value at a test form is the numerical sum of
    2.1.1 used in federer_4_3_2_6_test_form.  This is how the sum is
    read: Federer's proof (p. 439) compares both sides on test forms
    through the fibre sums of 4.1.25 (families of n-vectors with finite
    total mass); for the currents themselves 4.3.2 specifies no
    topology, and finitely many nonzero terms make every reading
    (weak, M or F_K summability) agree.  Also g is differentiable
    at every point of g^-1{z} (part of the conclusion), so that
    sign[det Dg(y)] is defined on the whole fibre.

    Proof (completing Federer's p. 439, which ends with the integral
    identity on Borel sets E): F_K dense countable set C of test forms
    (4.3.1, p. 437; map_slice_test_flat_dense); the test-form version
    for every chi in C, with one null set (countable union); finiteness
    of g^-1{z} cap B(0,M) and <T,f,y>, <T,g o f,z> in F_(k,K)(U) for
    L^n almost all z ((4) for f and for g o f; null images under the
    Lipschitzian replacement of g, 2.10.11); the difference of both
    sides lies in F_(k,K)(U), vanishes on C, hence is 0 by
    |Z(phi)| <= F_K(Z) F_K(phi) (4.1.12, p. 367).
    Divergence: none in the hypotheses (g locally Lipschitzian on R^n;
    T flat in U, conditions of 4.3.1).  The meaning of the sum is fixed
    as above (finitely many nonzero terms). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialDirectional InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  ExteriorDeterminant CurrentDomain CurrentSpaces FlatCurrentsUP
  FlatCurrentFinite SmoothCompactSet SmoothTestSpaces
  CurrentFlatFormSeminormLaws EuclideanLebesgueDimensions
  NormCompactFunctionBound OpenLocalLipschitzCompact LipschitzUP
  LipschitzBasic LipschitzConstantSealed MetricLocalLipschitzComposition
  MeasureUP MeasureAlmostUP MeasureAlmostBasic EuclideanLinearMaps
  MapSliceDefinition MapSliceTestDense SlicePropertiesFlat
  SlicePropertiesDegreeLocal SlicePropertiesDegreeFinite NumericalSum.
From mathcomp Require Import lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceDegreeCurrents.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Full:=(fun _:Y=>True).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation Flat K:=(@current_flat_test_seminorm R h2 N k U hU K).

(** Source for [slice_degree_dense_sum]: passage from test forms to
    currents in Federer 4.3.2 (6), p. 438: if G and the Z(y), y in F,
    lie in F_(k,K)(U), Z(y) = 0 for y in A outside the finite set F c A,
    and G(chi) is the numerical sum (2.1.1) over A of a(y) Z(y)(chi) for
    chi in an F_K dense set C (4.3.1, p. 437), then G = sum_(y in F)
    a(y) Z(y).  Supporting lemma (a recorded proof detail). *)
Lemma slice_degree_dense_sum (K:smooth_compact_set hNX U) (C0:set (DT k))
    (G:C k) (F:{fset Y}) (a:Y->R) (Z:Y->C k) (A:set Y):
  (forall (psi:DT k) (eps:R),0<eps->exists chi,C0 chi /\
    Flat K (psi-chi)<eps)->
  FlatK k K G->(forall y,y \in F->FlatK k K (Z y))->
  (forall y,y \in F->A y)->(forall y,A y->y \notin F->Z y=0)->
  (forall chi,C0 chi->exists v:Y->\bar R,
    (forall y,A y->v y=(a y*value k (Z y) chi)%:E) /\
    numerical_sum A v=Some (value k G chi)%:E)->
  G=\sum_(y <- F) a y*:Z y.
Proof.
move=>hC hG hZ hA hOff hv.
apply/eqP;rewrite -subr_eq0;apply/eqP.
apply:(slice_degree_dense_zero hC);first exact:slice_degree_flat_sum hG hZ.
move=>chi hchi;have[v [hv1 hv2]]:=hv chi hchi.
exact:(slice_degree_sum_value hA hOff hv1 hv2).
Qed.

Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Variable g:Y->Y.
Hypothesis hgLoc:@is_locally_metric_lipschitz R YT YT setT g.
Local Notation gf:=(fun x:X=>g (f x)).
Local Notation hgf:=(@metric_local_lipschitz_composition R XT YT YT U Full
  f g (fun _ _=>Logic.I) hLocal hgLoc).
Local Notation sliceF T hT y:=
  (@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation sliceG T hT z:=(@map_slice R h2 N n k U hU gf hgf T hT z).

(** Source for [federer_4_3_2_6]: "If g : R^n -> R^n is locally
    Lipschitzian, then <T,g o f,z> = sum_(y in g^-1{z}) sign[det Dg(y)]
    <T,f,y> for L^n almost all z", Federer 4.3.2 (6), p. 438, proof
    p. 439.  Direct formalisation with Federer's quantifier order: for
    L^n almost all z, g is differentiable at every y in g^-1{z}, the
    terms vanish off a finite set F c g^-1{z}, and <T,g o f,z> is the
    finite sum over F as a current.  D(y) is Dg(y) for y in g^-1{z}. *)
Theorem federer_4_3_2_6 (T:C (k+n)) (hT:flat (k+n) T):
  measure_almost_everywhere Leb [set z|exists (F:{fset Y}) (D:Y->Hom Y Y),
    [/\ forall y,y \in F->g y=z,
     forall y,g y=z->has_norm_differential NY NY Full g y (D y),
     forall y,g y=z->y \notin F->sliceF T hT y=0 &
     sliceG T hT z=\sum_(y <- F)
       Num.sg (@euclidean_det R n (hom_as_linear (D y)))*:sliceF T hT y]].
Proof.
have[K hK]:=hT.
have hSpt:=@flat_current_supported_support R h2 N (k+n) U hU K T hK.
have[M [hM hBound]]:=@norm_class_zero_compact_bounded R X Y NX NY hNX hNY U
  (smooth_compact_carrier K) f (smooth_compact_is_compact K)
  (smooth_compact_in_domain K)
  (@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U f hU hLocal).
have hM0:0<=M:=ltW hM.
have hOff y:M<NY y->sliceF T hT y=0.
  move=>hy;apply:(@slice_degree_slice_off_image R h2 N n k U hU f hLocal T
    hT y)=>x hx hfx.
  by have:=hBound x (hSpt x hx);rewrite hfx;lra.
have[C0 [hCc hCd]]:=map_slice_test_flat_dense h2 k hU K.
have hA:=measure_almost_everywhere_countable hLeb hCc (fun chi _=>
  @federer_4_3_2_6_test_form R h2 N n k U hU f hLocal g hgLoc T hT chi).
have hB:=@slice_degree_fibre_finite R n g hgLoc M hM0.
have hD:=@slice_degree_fibre_differentiable R n g hgLoc.
have hE:=@slice_degree_fibre_flat R h2 N n k U hU f hLocal g hgLoc K T hK hT
  M hM0.
have hLg:=LipschitzConstant.laws
  (@norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U gf
    (smooth_compact_carrier K) hU hgf (smooth_compact_is_compact K)
    (smooth_compact_in_domain K)).
have h4:=@federer_4_3_2_4 R h2 N n U hU gf hgf K _ hLg k T hK hT.
have hAB:=measure_almost_everywhere_and hLeb hA hB.
have hDE:=measure_almost_everywhere_and hLeb hD
  (measure_almost_everywhere_and hLeb hE h4).
apply:(measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hAB hDE)).
move=>z [[hAz hBz] [hDz [hEz [_ hGz]]]].
have[F hF]:=finite_fsetP.1 hBz.
have hF1 y:y \in F->NY y<=M /\ g y=z.
  by move=>hy;have hS:[set` F] y:=hy;rewrite -hF in hS.
have hF2 y:NY y<=M->g y=z->y \in F.
  move=>h1 h3;have hS:[set y|NY y<=M /\ g y=z] y:=conj h1 h3.
  by rewrite hF in hS.
have hOffF y:g y=z->y \notin F->sliceF T hT y=0.
  move=>hy hyF;apply:hOff;rewrite ltNge;apply/negP=>hyM.
  by move/negP:hyF;apply;exact:hF2.
have hEx y:exists D:Hom Y Y,g y=z->has_norm_differential NY NY Full g y D.
  case:(pselect (g y=z))=>[hy|hy];last by exists 0.
  by have[D hD0]:=hDz y hy;exists D.
have[D hDD]:=choice hEx.
exists F, D;split;[by move=>y /hF1[]|exact:hDD|exact:hOffF|].
have hFl y:y \in F->FlatK k K (sliceF T hT y).
  by move=>hy;have[h1 h3]:=hF1 y hy;exact:hEz y h1 h3.
have hChi chi:C0 chi->exists v:Y->\bar R,(forall y,g y=z->
    v y=(Num.sg (@euclidean_det R n (hom_as_linear (D y)))*
      value k (sliceF T hT y) chi)%:E) /\
    numerical_sum [set y|g y=z] v=Some (value k (sliceG T hT z) chi)%:E.
  move=>hchi;have[v [hOn hSum]]:=hAz chi hchi.
  exists v;split;last exact:hSum.
  move=>y hy;have[D0 [hD0 hv]]:=hOn y hy.
  by rewrite hv (norm_differential_unique hNY hNY hD0 (hDD y hy)).
exact:(slice_degree_dense_sum (K:=K) (C0:=C0) (G:=sliceG T hT z) (F:=F)
  (a:=fun y=>Num.sg (@euclidean_det R n (hom_as_linear (D y))))
  (Z:=fun y=>sliceF T hT y) (A:=[set y|g y=z]) hCd hGz hFl
  (fun y hy=>(hF1 y hy).2) hOffF hChi).
Qed.

End SliceDegreeCurrents.
