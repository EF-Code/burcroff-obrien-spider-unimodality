#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <algorithm>
#include <tuple>
#include <map>
#include <cstdlib>
using P=std::vector<mpz_class>;
P mul(const P& a,std::initializer_list<int> b) {
 P v(a.size()+b.size()-1);size_t j=0;
 for(int c:b) {if(c) for(size_t i=0;i<a.size();i++) mpz_addmul_ui(v[i+j].get_mpz_t(),a[i].get_mpz_t(),c);j++;}
 return v;
}
P plus(const P&a,const P&b,int shift=0){P v=a;v.resize(std::max(v.size(),b.size()+shift));for(size_t i=0;i<b.size();i++)v[i+shift]+=b[i];return v;}
P sub(const P&a,const P&b,int shift){P v=a;v.resize(std::max(v.size(),b.size()+shift));for(size_t i=0;i<b.size();i++)v[i+shift]-=b[i];while(v.size()>1&&v.back()==0)v.pop_back();return v;}
P make(const P& X,const P& Q,const P& R,int a,int b,int c,bool correct){P f=plus(X,Q,1);if(correct&&a==0) f=sub(f,R,b+c+1);return f;}
int mode(const P&p){return std::max_element(p.begin(),p.end())-p.begin();}
bool unimodal(const P&p){int k=mode(p);for(int i=0;i<k;i++)if(p[i]>p[i+1])return false;for(int i=k;i+1<(int)p.size();i++)if(p[i]<p[i+1])return false;return true;}
bool lr(P a,P b){size_t n=std::max(a.size(),b.size());a.resize(n);b.resize(n);mpz_class l,r;for(size_t i=0;i+1<n;i++){mpz_mul(l.get_mpz_t(),a[i].get_mpz_t(),b[i+1].get_mpz_t());mpz_mul(r.get_mpz_t(),a[i+1].get_mpz_t(),b[i].get_mpz_t());if(l<r)return false;}return true;}
long long base=0,actual=0,checks=0,lc_cases=0,lc_checks=0;std::vector<std::tuple<int,int,int,int>> exceptions;
void pair_base(const P&f,const P&g,int a,int b,int c,int kind) {
 base++;checks+=std::max(f.size(),g.size())-1;
 bool l=lr(f,g),r=lr(g,plus(P{0},f,1));
 if(!l) exceptions.emplace_back(a,b,c,kind);
 if(!r){std::cerr<<"UPPER FAILURE "<<a<<" "<<b<<" "<<c<<" "<<kind<<"\n";std::exit(2);}
 if(!l&&!(c==0&&kind==1&&(a==3||a==4))){std::cerr<<"LOWER FAILURE "<<a<<" "<<b<<" "<<c<<" "<<kind<<"\n";std::exit(3);}
}
void pair_actual(const P&f,const P&g,int a,int b,int c,int kind){
 actual++;int i=mode(f),j=mode(g);
 if(!unimodal(f)||!unimodal(g)||!(i<=j&&j<=i+1)){std::cerr<<"MODE FAILURE "<<a<<" "<<b<<" "<<c<<" "<<kind<<" "<<i<<" "<<j<<"\n";std::exit(4);}
}
int main(int argc,char**argv){
 int S=argc>1?std::atoi(argv[1]):540;P Xc{1},Qc{1},R{1};
 for(int c=0;c<S;c++){
  P Xa=Xc,prev;
  P Xnext=mul(Xc,{1,3,2}),Qnext=mul(Qc,{1,3,1});
  for(int a=0;a+c<S;a++){
   P f=make(Xa,Qc,R,a,0,c,false);
   ++lc_cases;
   for(size_t i=1;i+1<f.size();++i){
    ++lc_checks;
    if(f[i]*f[i]<f[i-1]*f[i+1]){std::cerr<<"BASE LC FAILURE "<<a<<" "<<c<<" "<<i<<"\n";return 6;}
   }
   P Gadd=make(mul(Xa,{1,1}),Qc,R,a+1,0,c,false);
   pair_base(f,Gadd,a,0,c,0);
   if(a>0){P Gchange=make(mul(prev,{1,2}),mul(Qc,{1,2}),R,a-1,1,c,false);pair_base(f,Gchange,a,0,c,1);}
   P Ftwo=mul(f,{1,2});
   P Gthree=make(mul(Xa,{1,3,2}),Qnext,R,a,0,c+1,false);
   pair_base(Ftwo,Gthree,a,1,c,2);
   prev=Xa;Xa=mul(Xa,{1,1});
  }
  // corrected pairs when a=0,1; after b>=c+5 correction
  // starts beyond the possible earliest mode in both graphs.
  P Xb=Xc,Qb=Qc;
  for(int b=0;b<c+5;b++){
   P f0=make(Xb,Qb,R,0,b,c,true),f1=make(mul(Xb,{1,1}),Qb,R,1,b,c,true);
   pair_actual(f0,f1,0,b,c,0);
   P Gchange=make(mul(Xb,{1,2}),mul(Qb,{1,2}),R,0,b+1,c,true);
   pair_actual(f1,Gchange,1,b,c,1);
   if(b>0){
    // X gains factor (1+z), Q remove high factor and add ternary.
    P qprev; qprev.resize(Qb.size()-1);qprev[0]=Qb[0];for(size_t i=1;i<qprev.size();i++)qprev[i]=Qb[i]-2*qprev[i-1];
    if(Qb.back()!=2*qprev.back()){std::cerr<<"division";return 5;}
    P Gthree=make(mul(Xb,{1,1}),mul(qprev,{1,3,1}),mul(R,{1,1}),0,b-1,c+1,true);
    pair_actual(f0,Gthree,0,b,c,2);
   }
   Xb=mul(Xb,{1,2});Qb=mul(Qb,{1,2});
  }
  Xc=Xnext;Qc=Qnext;R=mul(R,{1,1});
  if(c%20==0)std::cerr<<c<<" "<<base<<" "<<actual<<"\n";
 }
 std::cout<<"{\"threshold\":"<<S<<",\"base_pairs\":"<<base<<",\"corrected_pairs\":"<<actual<<",\"base_adjacent_ranks_lower_bound\":"<<checks<<",\"lc_cases\":"<<lc_cases<<",\"lc_determinants\":"<<lc_checks<<",\"exceptions\":[";
 bool first=true;for(auto [a,b,c,k]:exceptions){if(!first)std::cout<<",";first=false;std::cout<<"["<<a<<","<<b<<","<<c<<","<<k<<"]";}std::cout<<"]}\n";
}
